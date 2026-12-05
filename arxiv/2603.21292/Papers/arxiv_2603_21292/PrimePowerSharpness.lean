module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dao Nguyen Van Anh, Steven Senger, Dung The
   Tran, Le Anh Vinh, "Parabolic distance in $\mathbb F_q^2$: a sharp exponent and new results",
   arXiv:2603.21292, https://arxiv.org/abs/2603.21292. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21292.Basic

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Prime-Power Sharpness Constructions for the Planar Parabolic Distance

This module formalizes, under standard Lean axioms, the subfield–subspace sandwich constructions
showing sharpness of the parabolic distance exponents over finite extension fields:

1. A general linear-algebraic and finite-field subfield–subspace sandwich theorem: whenever `m ∣ n`
   and `d₁ ≤ m ≤ d₂ ≤ n`, any finite field `F` of cardinality `p ^ n` contains a subfield `H` of
   size `p ^ m` together with additive subgroups `U ≤ H ≤ V` of sizes `p ^ d₁` and `p ^ d₂`, and
   the Cartesian product `E = U × V ⊆ F × F` satisfies `maxVerticalSlice E = |V|` and
   `parabolicDistSet E = V` identically.
2. Sharpness of the `3 / 2` full-distance threshold over odd prime-power fields `F` of cardinality
   `q = p ^ (2 * m)` for every rational `ε ∈ (0, 1 / 2)` satisfying `(1 - ε) * (2 * m) ∈ ℤ`,
   together with existence of arbitrarily large odd prime-power fields `GaloisField p n` achieving
   `|E| = q ^ (3 / 2 - ε)` and `|Δ_P(E)| = q ^ (1 - ε) ≤ δ * q`, and an elementary
   prime-divisibility refutation of literal equality `|E| = q ^ (3 / 2 - 1 / 4)` on
   `GaloisField p 2`.
3. Exact slice-parameterized prime-power sharpness over finite fields `F` of cardinality
   `q = p ^ (k * m)` for every rational `ε ∈ (0, 1)`, achieving `K_E = q ^ (1 - ε)`,
   `|E| = q ^ (3 / 2 - 3 * ε / 2) = q * K_E ^ (1 / 2) / q ^ ε`, and `|Δ_P(E)| = q ^ (1 - ε)`,
   along with joint existence of admissible parameters `(k, m)` and sets `E` over arbitrarily large
   odd prime-power fields `GaloisField p (k * m)`.

## Main declarations

- `Papers.arxiv_2603_21292.exists_le_submodule_finrank_eq`,
  `Papers.arxiv_2603_21292.exists_submodule_le_finrank_eq`: existence of intermediate subspaces
  of prescribed `finrank` above and below a given subspace in a finite-dimensional vector space.
- `Papers.arxiv_2603_21292.exists_subfield_sandwich`: existence of a subfield `H : Subfield F`
  and additive subgroups `U, V : AddSubgroup F` with `U ≤ H.toAddSubgroup ≤ V` and cardinalities
  `p ^ d₁`, `p ^ m`, `p ^ d₂` in any finite field `F` of cardinality `p ^ n` (`m ∣ n`,
  `d₁ ≤ m ≤ d₂ ≤ n`).
- `Papers.arxiv_2603_21292.parabolicDistSet_subfield_sandwich`,
  `Papers.arxiv_2603_21292.exists_product_parabolicDistSet_eq_pow`: exact product identity
  `parabolicDistSet (U_fin ×ˢ V_fin) = V_fin` and `maxVerticalSlice (U_fin ×ˢ V_fin) = V_fin.card`
  for `U ≤ H.toAddSubgroup ≤ V`.
- `Papers.arxiv_2603_21292.exists_primePowerCounterexample`,
  `Papers.arxiv_2603_21292.exists_arbitrarily_large_primePowerCounterexample`,
  `Papers.arxiv_2603_21292.exists_finiteField_primePowerCounterexample`: prime-power sharpness
  of the `3 / 2` exponent (`|E| = q ^ (3 / 2 - ε)` and `|Δ_P(E)| = q ^ (1 - ε)`), including
  clean existential finite-field existence.
- `Papers.arxiv_2603_21292.not_exists_card_eq_rpow_three_halves_sub_quarter_galoisField_two`,
  `Papers.arxiv_2603_21292.exists_odd_primePower_gt_not_exists_card_eq_rpow`,
  `Papers.arxiv_2603_21292.not_forall_eps_eventually_odd_field_exists_card_eq_rpow`:
  prime-divisibility obstruction showing that literal equality `|E| = q ^ (3 / 2 - ε)` cannot
  hold for all sufficiently large odd prime-power finite fields when `q ^ (3 / 2 - ε)` is
  non-integral.
- `Papers.arxiv_2603_21292.exists_primePowerExactSharpness`,
  `Papers.arxiv_2603_21292.exists_params_and_set_primePowerExactSharpness`,
  `Papers.arxiv_2603_21292.exists_finiteField_primePowerExactSharpness`: exact prime-power
  sharpness of the vertical-slice lower bound (`K_E = q ^ (1 - ε)`,
  `|E| = q * K_E ^ (1 / 2) / q ^ ε`, `|Δ_P(E)| = q ^ (1 - ε)`), joint parameter existence, and
  existential finite-field non-vacuity witness.

## Source correspondence

In `parabolicDistances.tex` (`arXiv:2603.21292`):
- `\label{thm2}` (part 2) and `\label{sec:prime-counterexample}`:
  `exists_le_submodule_finrank_eq`, `parabolicDistSet_subfield_sandwich`,
  `exists_primePowerCounterexample`, `exists_arbitrarily_large_primePowerCounterexample`,
  `exists_finiteField_primePowerCounterexample`,
  `not_exists_card_eq_rpow_three_halves_sub_quarter_galoisField_two`,
  `exists_odd_primePower_gt_not_exists_card_eq_rpow`, and
  `not_forall_eps_eventually_odd_field_exists_card_eq_rpow`.
- `\label{section6}`:
  `exists_submodule_le_finrank_eq`, `exists_subfield_sandwich`,
  `exists_product_parabolicDistSet_eq_pow`, `exists_primePowerExactSharpness`,
  `exists_params_and_set_primePowerExactSharpness`, and
  `exists_finiteField_primePowerExactSharpness`.

## Formalization Notes

In `arXiv:2603.21292`, Proposition 8 states that for
every sufficiently large odd prime power `q` and rational `ε ∈ (0, 1 / 2)`, there exists
`E ⊆ F_q^2` with exact cardinality `|E| = q ^ (3 / 2 - ε)` and `|Δ_P(E)| = o(q)`. As the proof
itself notes on its first line, the subfield construction chooses `q = p ^ (2 * m)` with positive
integer `m` such that `(1 - ε) * 2 * m` is an integer (a divisibility condition that the authors
state explicitly in Proposition 17). Without restricting
`q` to that infinite family of even-degree prime powers, `q ^ (3 / 2 - ε)` need not be an integer:
for instance, when `ε = 1 / 4` and `q = p ^ 2`, `q ^ (3 / 2 - 1 / 4) = p ^ (5 / 2)` is irrational
for every prime `p`, as verified in
`not_exists_card_eq_rpow_three_halves_sub_quarter_galoisField_two`,
`exists_odd_primePower_gt_not_exists_card_eq_rpow`, and
`not_forall_eps_eventually_odd_field_exists_card_eq_rpow`. Both the fixed-field statement under the
proof's integrality condition (`exists_primePowerCounterexample`) and the arbitrarily large
even-degree prime-power statements (`exists_arbitrarily_large_primePowerCounterexample` and
`exists_finiteField_primePowerCounterexample`) are proved here.
-/

public section

namespace Papers.arxiv_2603_21292

/-! ### 1. Subfield–subspace sandwich construction over finite fields -/

section SubfieldSandwich

/-- In a finite-dimensional vector space `W` over a division ring `K`, any subspace `S` with
`Module.finrank K S ≤ d₂ ≤ Module.finrank K W` is contained in a `d₂`-dimensional subspace `V` of
`W`. -/
theorem exists_le_submodule_finrank_eq
    {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (S : Submodule K W) {d₂ : ℕ}
    (hdS : Module.finrank K S ≤ d₂) (hdW : d₂ ≤ Module.finrank K W) :
    ∃ V : Submodule K W, S ≤ V ∧ Module.finrank K V = d₂ := by
  suffices ∀ (k : ℕ) (T : Submodule K W),
      Module.finrank K T + k ≤ Module.finrank K W →
        ∃ V : Submodule K W, T ≤ V ∧ Module.finrank K V = Module.finrank K T + k by
    obtain ⟨V, hSV, hdim⟩ := this (d₂ - Module.finrank K S) S (by omega)
    exact ⟨V, hSV, by omega⟩
  intro k
  induction k with
  | zero =>
      intro T _
      exact ⟨T, le_rfl, Nat.add_zero _⟩
  | succ k ih =>
      intro T hTk
      have hT_ne_top : T ≠ ⊤ := by
        intro htop
        rw [Submodule.eq_top_iff_finrank_eq.mp htop] at hTk
        omega
      have hex : ∃ x : W, x ∉ T := by
        by_contra h_all
        push Not at h_all
        exact hT_ne_top (Submodule.eq_top_iff'.mpr h_all)
      rcases hex with ⟨x, hx⟩
      let T' : Submodule K W := T ⊔ Submodule.span K {x}
      have hT'_dim : Module.finrank K T' = Module.finrank K T + 1 :=
        Submodule.finrank_sup_span_singleton hx
      obtain ⟨V, hT'V, hVdim⟩ := ih T' (by omega)
      exact ⟨V, le_sup_left.trans hT'V, by omega⟩

/-- In a finite-dimensional vector space `W` over a division ring `K`, any subspace `S` contains a
`d₁`-dimensional subspace `U` of `W` whenever `d₁ ≤ Module.finrank K S`. -/
theorem exists_submodule_le_finrank_eq
    {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (S : Submodule K W) {d₁ : ℕ} (hd₁ : d₁ ≤ Module.finrank K S) :
    ∃ U : Submodule K W, U ≤ S ∧ Module.finrank K U = d₁ := by
  have hbot : Module.finrank K (⊥ : Submodule K S) ≤ d₁ := by simp
  obtain ⟨U₀, _, hU₀_dim⟩ := exists_le_submodule_finrank_eq (⊥ : Submodule K S) hbot hd₁
  refine ⟨U₀.map S.subtype, Submodule.map_subtype_le S U₀, ?_⟩
  exact (U₀.equivMapOfInjective S.subtype S.injective_subtype).finrank_eq.symm.trans hU₀_dim

/-- Given a finite field `F` of cardinality `p ^ n` (`0 < m`, `0 < n`, `m ∣ n`) and dimensions
`d₁ ≤ m ≤ d₂ ≤ n`, there exist a subfield `H : Subfield F` and additive subgroups
`U, V : AddSubgroup F` satisfying `U ≤ H.toAddSubgroup`, `H.toAddSubgroup ≤ V`,
`Nat.card U = p ^ d₁`, `Nat.card H = p ^ m`, and `Nat.card V = p ^ d₂`. -/
theorem exists_subfield_sandwich
    {p : ℕ} [Fact p.Prime] {m n d₁ d₂ : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n)
    (hd₁ : d₁ ≤ m) (hm₂ : m ≤ d₂) (hd₂ : d₂ ≤ n)
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = p ^ n) :
    ∃ (H : Subfield F) (U V : AddSubgroup F),
      U ≤ H.toAddSubgroup ∧
      H.toAddSubgroup ≤ V ∧
      Nat.card U = p ^ d₁ ∧
      Nat.card H = p ^ m ∧
      Nat.card V = p ^ d₂ := by
  classical
  let K₀ := GaloisField p m
  let L := GaloisField p n
  let _ : Fintype L := Fintype.ofFinite L
  have hL_card : Fintype.card L = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  let ψ : L ≃+* F := FiniteField.ringEquivOfCardEq (hL_card.trans hq.symm)
  have hK₀_dim : Module.finrank (ZMod p) K₀ = m := GaloisField.finrank p hm.ne'
  have hL_dim : Module.finrank (ZMod p) L = n := GaloisField.finrank p hn.ne'
  have hdim_dvd : Module.finrank (ZMod p) K₀ ∣ Module.finrank (ZMod p) L := by
    rwa [hK₀_dim, hL_dim]
  obtain ⟨φ⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K₀) (L := L) hdim_dvd
  let H₀ : Subfield L := φ.toRingHom.fieldRange
  let S₀ : Submodule (ZMod p) L := LinearMap.range φ.toLinearMap
  have hS₀_carrier : (S₀ : Set L) = (H₀ : Set L) := by
    ext x
    simp [S₀, H₀]
  have hS₀_dim : Module.finrank (ZMod p) S₀ = m := by
    rw [← (LinearEquiv.ofInjective φ.toLinearMap φ.injective).finrank_eq, hK₀_dim]
  obtain ⟨U₀, hU₀_le, hU₀_dim⟩ :=
    exists_submodule_le_finrank_eq S₀ (hS₀_dim.symm ▸ hd₁)
  obtain ⟨V₀, hV₀_ge, hV₀_dim⟩ :=
    exists_le_submodule_finrank_eq S₀ (hS₀_dim ▸ hm₂) (hL_dim.symm ▸ hd₂)
  let H : Subfield F := H₀.map ψ.toRingHom
  let U : AddSubgroup F := U₀.toAddSubgroup.map ψ.toAddMonoidHom
  let V : AddSubgroup F := V₀.toAddSubgroup.map ψ.toAddMonoidHom
  have hUH : U ≤ H.toAddSubgroup := by
    rintro _ ⟨x, hx, rfl⟩
    have hxH₀ : x ∈ H₀ := by
      change x ∈ (H₀ : Set L)
      rw [← hS₀_carrier]
      exact hU₀_le hx
    exact ⟨x, hxH₀, rfl⟩
  have hHV : H.toAddSubgroup ≤ V := by
    rintro _ ⟨x, hx, rfl⟩
    have hxS₀ : x ∈ S₀ := by
      change x ∈ (S₀ : Set L)
      rw [hS₀_carrier]
      exact hx
    exact ⟨x, hV₀_ge hxS₀, rfl⟩
  have hcard_map : ∀ (A : Set L), Nat.card (ψ '' A) = Nat.card A := fun A ↦
    Nat.card_congr (Equiv.Set.image ψ.toEquiv A ψ.injective).symm
  have hU_card : Nat.card U = p ^ d₁ := by
    have hset : (U : Set F) = ψ '' (U₀ : Set L) := by ext; simp [U]
    calc Nat.card U = Nat.card (U : Set F) := rfl
      _ = Nat.card (U₀ : Set L) := by rw [hset, hcard_map]
      _ = Nat.card U₀ := rfl
      _ = p ^ d₁ := by
          rw [← FiniteField.pow_finrank_eq_natCard p U₀, hU₀_dim]
  have hH_card : Nat.card H = p ^ m := by
    have hset : (H : Set F) = ψ '' (S₀ : Set L) := by
      ext y
      simp [H, hS₀_carrier]
    calc Nat.card H = Nat.card (H : Set F) := rfl
      _ = Nat.card (S₀ : Set L) := by rw [hset, hcard_map]
      _ = Nat.card S₀ := rfl
      _ = p ^ m := by
          rw [← FiniteField.pow_finrank_eq_natCard p S₀, hS₀_dim]
  have hV_card : Nat.card V = p ^ d₂ := by
    have hset : (V : Set F) = ψ '' (V₀ : Set L) := by ext; simp [V]
    calc Nat.card V = Nat.card (V : Set F) := rfl
      _ = Nat.card (V₀ : Set L) := by rw [hset, hcard_map]
      _ = Nat.card V₀ := rfl
      _ = p ^ d₂ := by
          rw [← FiniteField.pow_finrank_eq_natCard p V₀, hV₀_dim]
  exact ⟨H, U, V, hUH, hHV, hU_card, hH_card, hV_card⟩

/-- Master subfield–sandwich product lemma: if `H` is a subfield of a finite field `F` and
`U, V : AddSubgroup F` satisfy `U ≤ H.toAddSubgroup` and `H.toAddSubgroup ≤ V`, then for the
corresponding `Finset`s `U_fin` and `V_fin`, the Cartesian product `E = U_fin ×ˢ V_fin` satisfies
`E.card = U_fin.card * V_fin.card`, `maxVerticalSlice E = V_fin.card`, and
`parabolicDistSet E = V_fin`. -/
theorem parabolicDistSet_subfield_sandwich
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (H : Subfield F) (U V : AddSubgroup F)
    [DecidablePred (· ∈ U)] [DecidablePred (· ∈ V)]
    (hUH : U ≤ H.toAddSubgroup) (hHV : H.toAddSubgroup ≤ V) :
    let U_fin : Finset F := Finset.univ.filter (· ∈ U)
    let V_fin : Finset F := Finset.univ.filter (· ∈ V)
    let E : Finset (F × F) := U_fin ×ˢ V_fin
    E.card = U_fin.card * V_fin.card ∧
      maxVerticalSlice E = V_fin.card ∧
      parabolicDistSet E = V_fin ∧
      (parabolicDistSet E).card = V_fin.card := by
  intro U_fin V_fin E
  have h0U : (0 : F) ∈ U_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, U.zero_mem⟩
  have h0V : (0 : F) ∈ V_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, V.zero_mem⟩
  have hcard : E.card = U_fin.card * V_fin.card := Finset.card_product U_fin V_fin
  have hslice : maxVerticalSlice E = V_fin.card :=
    maxVerticalSlice_product U_fin V_fin ⟨0, h0U⟩
  have hdist : parabolicDistSet E = V_fin := by
    ext t
    rw [mem_parabolicDistSet_product_iff]
    constructor
    · rintro ⟨u, hu, u', hu', v, hv, v', hv', rfl⟩
      have huU : u ∈ U := (Finset.mem_filter.mp hu).2
      have hu'U : u' ∈ U := (Finset.mem_filter.mp hu').2
      have hvV : v ∈ V := (Finset.mem_filter.mp hv).2
      have hv'V : v' ∈ V := (Finset.mem_filter.mp hv').2
      have hdiffH : u - u' ∈ H := hUH (U.sub_mem huU hu'U)
      have hsqV : (u - u') ^ 2 ∈ V := hHV (H.pow_mem hdiffH 2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.add_mem (V.sub_mem hvV hv'V) hsqV⟩
    · intro ht
      exact ⟨0, h0U, 0, h0U, t, ht, 0, h0V, by ring⟩
  exact ⟨hcard, hslice, hdist, congrArg Finset.card hdist⟩

/-- Over any finite field `F` of cardinality `p ^ n` (`0 < m`, `0 < n`, `m ∣ n`) with integer
parameters `d₁ ≤ m ≤ d₂ ≤ n`, there exists a planar product set `E ⊆ F × F` with
`E.card = p ^ (d₁ + d₂)`, `maxVerticalSlice E = p ^ d₂`, and
`(parabolicDistSet E).card = p ^ d₂`. -/
theorem exists_product_parabolicDistSet_eq_pow
    {p : ℕ} [Fact p.Prime] {m n d₁ d₂ : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n)
    (hd₁ : d₁ ≤ m) (hm₂ : m ≤ d₂) (hd₂ : d₂ ≤ n)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = p ^ n) :
    ∃ E : Finset (F × F),
      E.card = p ^ (d₁ + d₂) ∧
      maxVerticalSlice E = p ^ d₂ ∧
      (parabolicDistSet E).card = p ^ d₂ := by
  classical
  obtain ⟨H, U, V, hUH, hHV, hU_card, _, hV_card⟩ :=
    exists_subfield_sandwich hm hn hdvd hd₁ hm₂ hd₂ hq
  rcases parabolicDistSet_subfield_sandwich H U V hUH hHV with ⟨hcardE, hslice, _, hcardΔ⟩
  have hU_fin : (Finset.univ.filter (· ∈ U)).card = p ^ d₁ := by
    rw [← Fintype.card_subtype (· ∈ U), ← Nat.card_eq_fintype_card]
    exact hU_card
  have hV_fin : (Finset.univ.filter (· ∈ V)).card = p ^ d₂ := by
    rw [← Fintype.card_subtype (· ∈ V), ← Nat.card_eq_fintype_card]
    exact hV_card
  refine ⟨Finset.univ.filter (· ∈ U) ×ˢ Finset.univ.filter (· ∈ V), ?_, ?_, ?_⟩
  · rw [hcardE, hU_fin, hV_fin, ← pow_add]
  · rw [hslice, hV_fin]
  · rw [hcardΔ, hV_fin]

private theorem odd_card_and_ringChar_ne_two_of_card_eq_pow
    {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = p ^ n) :
    Odd (Fintype.card F) ∧ ringChar F ≠ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hodd : Odd (Fintype.card F) := by
    rw [hq]
    exact (hp_prime.odd_of_ne_two hp).pow
  refine ⟨hodd, fun hchar ↦ ?_⟩
  have : CharP F 2 := ringChar.of_eq hchar
  obtain ⟨e, _, hcard2⟩ := FiniteField.card F 2
  have heven : Even (Fintype.card F) := by
    rw [hcard2]
    exact Even.pow_of_ne_zero even_two e.ne_zero
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private theorem nat_pow_eq_rpow_of_card_eq_pow
    {p n a : ℕ} {q : ℝ} (hq : q = ((p ^ n : ℕ) : ℝ))
    {α : ℝ} (hα : (a : ℝ) = (n : ℝ) * α) :
    ((p ^ a : ℕ) : ℝ) = q ^ α := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  calc ((p ^ a : ℕ) : ℝ)
      = (p : ℝ) ^ a := Nat.cast_pow p a
    _ = (p : ℝ) ^ (a : ℝ) := (Real.rpow_natCast (p : ℝ) a).symm
    _ = (p : ℝ) ^ ((n : ℝ) * α) := by rw [hα]
    _ = ((p : ℝ) ^ (n : ℝ)) ^ α := Real.rpow_mul hp0 (n : ℝ) α
    _ = ((p : ℝ) ^ n) ^ α := by rw [Real.rpow_natCast]
    _ = (((p ^ n : ℕ) : ℝ)) ^ α := by rw [← Nat.cast_pow]
    _ = q ^ α := by rw [hq]

end SubfieldSandwich

/-! ### 2. Prime-power sharpness of the `3 / 2` exponent and odd-square counterexample -/

section ExponentThreeHalvesSharpness

/-- Over any odd prime-power finite field `F` of cardinality `q = p ^ (2 * m)` (`p ≠ 2`, `0 < m`)
and any rational `ε ∈ (0, 1 / 2)` for which `(1 - ε) * (2 * m)` is an integer, `F` has odd
cardinality and characteristic different from `2`, and there exists `E ⊆ F × F` satisfying
`|E| = q ^ (3 / 2 - ε)` and `|Δ_P(E)| = q ^ (1 - ε)` (hence `|Δ_P(E)| / q = q ^ (-ε)`). -/
theorem exists_primePowerCounterexample
    {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {m : ℕ} (hm : 0 < m)
    (hm_int : ∃ d : ℤ, (d : ℝ) = (1 - (ε : ℝ)) * (2 * (m : ℝ)))
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = p ^ (2 * m)) :
    Odd (Fintype.card F) ∧
      ringChar F ≠ 2 ∧
      ∃ E : Finset (F × F),
        (E.card : ℝ) = (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2 - (ε : ℝ)) ∧
        ((parabolicDistSet E).card : ℝ) = (Fintype.card F : ℝ) ^ (1 - (ε : ℝ)) ∧
        ((parabolicDistSet E).card : ℝ) / (Fintype.card F : ℝ) =
          (Fintype.card F : ℝ) ^ (-(ε : ℝ)) := by
  have hn : 0 < 2 * m := by omega
  rcases odd_card_and_ringChar_ne_two_of_card_eq_pow hp hq with ⟨hodd, hchar⟩
  rcases hm_int with ⟨d, hd⟩
  have hε₀R : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε₀
  have hε₁R : (ε : ℝ) < 1 / 2 :=
    lt_of_lt_of_eq ((Rat.cast_lt (K := ℝ)).mpr hε₁) (by norm_num)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd_gt_mR : ((m : ℤ) : ℝ) < (d : ℝ) := by
    push_cast
    nlinarith
  have hd_gt_m : (m : ℤ) < d := by exact_mod_cast hd_gt_mR
  obtain ⟨d₂, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ d)
  have hd₂R : (d₂ : ℝ) = (1 - (ε : ℝ)) * (2 * (m : ℝ)) := by
    simpa using hd
  have hd₂_lt_2mR : (d₂ : ℝ) < ((2 * m : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hd₂_lt_2m : d₂ < 2 * m := by exact_mod_cast hd₂_lt_2mR
  have hm_le_d₂ : m ≤ d₂ := by omega
  obtain ⟨E, hE_card, _, hΔ_card⟩ :=
    exists_product_parabolicDistSet_eq_pow hm hn (dvd_mul_left m 2)
      le_rfl hm_le_d₂ hd₂_lt_2m.le hq
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pow : q = ((p ^ (2 * m) : ℕ) : ℝ) := congrArg (Nat.cast (R := ℝ)) hq
  have hE_eq : (E.card : ℝ) = q ^ ((3 : ℝ) / 2 - (ε : ℝ)) := by
    rw [hE_card]
    refine nat_pow_eq_rpow_of_card_eq_pow hq_pow ?_
    push_cast
    linarith
  have hΔ_eq : ((parabolicDistSet E).card : ℝ) = q ^ (1 - (ε : ℝ)) := by
    rw [hΔ_card]
    refine nat_pow_eq_rpow_of_card_eq_pow hq_pow ?_
    push_cast
    linarith
  have hΔ_div : ((parabolicDistSet E).card : ℝ) / q = q ^ (-(ε : ℝ)) := by
    calc ((parabolicDistSet E).card : ℝ) / q
        = q ^ (1 - (ε : ℝ)) / q ^ (1 : ℝ) := by rw [hΔ_eq, Real.rpow_one]
      _ = q ^ ((1 - (ε : ℝ)) - 1) := (Real.rpow_sub hq_pos _ _).symm
      _ = q ^ (-(ε : ℝ)) := by congr 1; ring
  exact ⟨hodd, hchar, E, hE_eq, hΔ_eq, hΔ_div⟩

/-- Arbitrarily large prime-power sharpness of the `3 / 2` exponent: for every rational
`ε ∈ (0, 1 / 2)`, every `δ > 0`, every threshold `Q₀ : ℕ`, and every odd prime `p`, there exists
`n > 0` such that `GaloisField p n` has odd cardinality `≥ Q₀` and characteristic `≠ 2`, and
carries a planar subset `E` with `|E| = q ^ (3 / 2 - ε)`, `|Δ_P(E)| = q ^ (1 - ε)`, and
`|Δ_P(E)| ≤ δ * q`. -/
theorem exists_arbitrarily_large_primePowerCounterexample
    {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) (Q₀ : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ,
      0 < n ∧
      Q₀ ≤ Nat.card (GaloisField p n) ∧
      Odd (Nat.card (GaloisField p n)) ∧
      ringChar (GaloisField p n) ≠ 2 ∧
      ∀ [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)],
        Q₀ ≤ Fintype.card (GaloisField p n) ∧
        Odd (Fintype.card (GaloisField p n)) ∧
        ∃ E : Finset (GaloisField p n × GaloisField p n),
          (E.card : ℝ) = (Fintype.card (GaloisField p n) : ℝ) ^ ((3 : ℝ) / 2 - (ε : ℝ)) ∧
          ((parabolicDistSet E).card : ℝ) =
            (Fintype.card (GaloisField p n) : ℝ) ^ (1 - (ε : ℝ)) ∧
          ((parabolicDistSet E).card : ℝ) ≤ δ * (Fintype.card (GaloisField p n) : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hden_pos : 0 < ε.den := ε.den_pos
  have hε₀R : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε₀
  have hnum_posR : (0 : ℝ) < (ε.num : ℝ) := by
    rw [Rat.cast_def] at hε₀R
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hden_pos)).mp hε₀R
  have hnum_pos : 0 < ε.num := by exact_mod_cast hnum_posR
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum_pos.le
  have ha_pos : 0 < a := by omega
  let b : ℕ := ε.den
  let t : ℕ := max 1 (max Q₀ ⌈δ⁻¹⌉₊)
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ht_ge_Q₀ : Q₀ ≤ t := (le_max_left Q₀ _).trans (le_max_right 1 _)
  have ht_ge_ceil : ⌈δ⁻¹⌉₊ ≤ t := (le_max_right Q₀ _).trans (le_max_right 1 _)
  let m : ℕ := t * b
  have hm_pos : 0 < m := Nat.mul_pos ht_pos hden_pos
  let n : ℕ := 2 * m
  have hn_pos : 0 < n := by omega
  have hnat_card : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n hn_pos.ne'
  have ht_le_n : t ≤ n := by
    calc t = t * 1 := (Nat.mul_one t).symm
      _ ≤ t * b := Nat.mul_le_mul_left t hden_pos
      _ ≤ 2 * (t * b) := Nat.le_mul_of_pos_left _ (by decide)
  have hQ₀_le_pow : Q₀ ≤ p ^ n := by
    calc Q₀ ≤ t := ht_ge_Q₀
      _ ≤ n := ht_le_n
      _ ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ p ^ n := Nat.pow_le_pow_left hp_prime.two_le n
  have hodd_pow : Odd (p ^ n) := (hp_prime.odd_of_ne_two hp).pow
  have hchar : ringChar (GaloisField p n) ≠ 2 := by
    rw [ringChar.eq (GaloisField p n) p]
    exact hp
  have hε_eq : (ε : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ha]
    push_cast
    rfl
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hm_int : ∃ d : ℤ, (d : ℝ) = (1 - (ε : ℝ)) * (2 * (m : ℝ)) := by
    refine ⟨2 * (t : ℤ) * ((b : ℤ) - (a : ℤ)), ?_⟩
    rw [hε_eq]
    simp only [m]
    push_cast
    field_simp [hb_ne]
  refine ⟨n, hn_pos, hnat_card ▸ hQ₀_le_pow, hnat_card ▸ hodd_pow, hchar, fun [Fintype _] [_] ↦ ?_⟩
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, hnat_card]
  rcases exists_primePowerCounterexample hε₀ hε₁ hp hm_pos hm_int hcard with
    ⟨hoddF, _, E, hE_card, hΔ_card, hΔ_div⟩
  refine ⟨hcard ▸ hQ₀_le_pow, hoddF, E, hE_card, hΔ_card, ?_⟩
  let q : ℝ := (Fintype.card (GaloisField p n) : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_eps : q ^ (ε : ℝ) = ((p ^ (2 * t * a) : ℕ) : ℝ) := by
    symm
    refine nat_pow_eq_rpow_of_card_eq_pow (congrArg (Nat.cast (R := ℝ)) hcard) ?_
    rw [hε_eq]
    simp only [n, m]
    push_cast
    field_simp [hb_ne]
  have ht_le_2ta : t ≤ 2 * t * a := by
    calc t = 1 * t * 1 := by ring
      _ ≤ 2 * t * a := Nat.mul_le_mul (Nat.mul_le_mul_right t (by decide)) ha_pos
  have hpow_gt_inv : δ⁻¹ ≤ q ^ (ε : ℝ) := by
    calc δ⁻¹ ≤ (⌈δ⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (t : ℝ) := by exact_mod_cast ht_ge_ceil
      _ ≤ ((2 * t * a : ℕ) : ℝ) := by exact_mod_cast ht_le_2ta
      _ ≤ ((2 ^ (2 * t * a) : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ ((p ^ (2 * t * a) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_left hp_prime.two_le (2 * t * a)
      _ = q ^ (ε : ℝ) := hq_eps.symm
  have hq_neg_eps : q ^ (-(ε : ℝ)) ≤ δ := by
    rw [Real.rpow_neg hq_pos.le]
    exact inv_le_of_inv_le₀ hδ hpow_gt_inv
  have hdiv_le : ((parabolicDistSet E).card : ℝ) / q ≤ δ := hΔ_div ▸ hq_neg_eps
  exact (div_le_iff₀ hq_pos).mp hdiv_le

/-- Existential finite-field form of prime-power `3 / 2` sharpness: for every rational
`ε ∈ (0, 1 / 2)`, every `δ > 0`, and every threshold `Q₀ : ℕ`, there exists an explicit odd-order
finite field `F` (realized by `GaloisField 3 n`) of cardinality `≥ Q₀` and characteristic `≠ 2`,
together with `E ⊆ F × F` satisfying `|E| = |F| ^ (3 / 2 - ε)` and
`|Δ_P(E)| = |F| ^ (1 - ε) ≤ δ * |F|`. -/
theorem exists_finiteField_primePowerCounterexample
    {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    {δ : ℝ} (hδ : 0 < δ) (Q₀ : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Q₀ ≤ Fintype.card F ∧
      Odd (Fintype.card F) ∧
      ringChar F ≠ 2 ∧
      ∃ E : Finset (F × F),
        (E.card : ℝ) = (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2 - (ε : ℝ)) ∧
        ((parabolicDistSet E).card : ℝ) = (Fintype.card F : ℝ) ^ (1 - (ε : ℝ)) ∧
        ((parabolicDistSet E).card : ℝ) ≤ δ * (Fintype.card F : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨n, _, _, _, hchar, hinst⟩ :=
    exists_arbitrarily_large_primePowerCounterexample hε₀ hε₁ hδ Q₀ (p := 3) (by decide)
  let _ : Fintype (GaloisField 3 n) := Fintype.ofFinite (GaloisField 3 n)
  let _ : DecidableEq (GaloisField 3 n) := Classical.decEq _
  obtain ⟨hQ₀, hodd, E, hE, hΔ, hδ_le⟩ := hinst
  exact ⟨GaloisField 3 n, inferInstance, inferInstance, inferInstance,
    hQ₀, hodd, hchar, E, hE, hΔ, hδ_le⟩

/-- Over `GaloisField p 2` (of cardinality `q = p ^ 2`) for any prime `p`, no planar subset `E`
can satisfy the literal identity `|E| = q ^ (3 / 2 - 1 / 4)`, because `p ^ (5 / 2)` is never an
integer. -/
theorem not_exists_card_eq_rpow_three_halves_sub_quarter_galoisField_two
    {p : ℕ} [Fact p.Prime] [Fintype (GaloisField p 2)] :
    ¬ ∃ E : Finset (GaloisField p 2 × GaloisField p 2),
      (E.card : ℝ) =
        (Fintype.card (GaloisField p 2) : ℝ) ^ ((3 : ℝ) / 2 - ((1 / 4 : ℚ) : ℝ)) := by
  rintro ⟨E, hE⟩
  have hp_prime : p.Prime := Fact.out
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide)]
  have hpow4R : ((E.card ^ 4 : ℕ) : ℝ) = ((p ^ 10 : ℕ) : ℝ) := by
    have h4 := congrArg (fun x : ℝ ↦ x ^ (4 : ℕ)) hE
    rw [hcard] at h4
    have hnonneg : (0 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrhs :
        (((p ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - ((1 / 4 : ℚ) : ℝ))) ^ (4 : ℕ) =
          ((p ^ 10 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnonneg]
      have hexp : ((3 : ℝ) / 2 - ((1 / 4 : ℚ) : ℝ)) * (4 : ℕ) = (5 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      push_cast
      ring
    calc ((E.card ^ 4 : ℕ) : ℝ) = (E.card : ℝ) ^ (4 : ℕ) := by push_cast; rfl
      _ = (((p ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2 - ((1 / 4 : ℚ) : ℝ))) ^ (4 : ℕ) := h4
      _ = ((p ^ 10 : ℕ) : ℝ) := hrhs
  have hpow4 : E.card ^ 4 = p ^ 10 := Nat.cast_injective hpow4R
  have hdvd1 : p ∣ E.card := hp_prime.dvd_of_dvd_pow (hpow4 ▸ dvd_pow_self p (by decide))
  rcases hdvd1 with ⟨b, hb⟩
  have hb4 : b ^ 4 = p ^ 6 := by
    apply Nat.mul_left_cancel (pow_pos hp_prime.pos 4)
    calc p ^ 4 * b ^ 4 = (p * b) ^ 4 := by ring
      _ = E.card ^ 4 := by rw [← hb]
      _ = p ^ 10 := hpow4
      _ = p ^ 4 * p ^ 6 := by ring
  have hdvd2 : p ∣ b := hp_prime.dvd_of_dvd_pow (hb4 ▸ dvd_pow_self p (by decide))
  rcases hdvd2 with ⟨c, rfl⟩
  have hc4 : c ^ 4 = p ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hp_prime.pos 4)
    calc p ^ 4 * c ^ 4 = (p * c) ^ 4 := by ring
      _ = p ^ 6 := hb4
      _ = p ^ 4 * p ^ 2 := by ring
  have hdvd3 : p ∣ c := hp_prime.dvd_of_dvd_pow (hc4 ▸ dvd_pow_self p (by decide))
  have hc_pos : 0 < c := by
    by_contra hc0
    have hc_eq0 : c = 0 := by omega
    rw [hc_eq0] at hc4
    exact (pow_pos hp_prime.pos 2).ne' (by simpa using hc4.symm)
  have hp_le_c : p ≤ c := Nat.le_of_dvd hc_pos hdvd3
  have hp4_le_p2 : p ^ 4 ≤ p ^ 2 := hc4 ▸ Nat.pow_le_pow_left hp_le_c 4
  exact (Nat.pow_lt_pow_right hp_prime.one_lt (by decide : 2 < 4)).not_ge hp4_le_p2

/-- For every threshold `Q₀ : ℕ`, there exists an odd prime `p` such that `GaloisField p 2` has odd
prime-power cardinality `q = p ^ 2 ≥ Q₀` and characteristic `≠ 2`, yet admits no subset `E` with
`|E| = q ^ (3 / 2 - 1 / 4)`, refuting universal quantification over all sufficiently large odd
prime powers `q` at `ε = 1 / 4`. -/
theorem exists_odd_primePower_gt_not_exists_card_eq_rpow (Q₀ : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      p ≠ 2 ∧
      Q₀ ≤ Nat.card (GaloisField p 2) ∧
      Odd (Nat.card (GaloisField p 2)) ∧
      ringChar (GaloisField p 2) ≠ 2 ∧
      ∀ [Fintype (GaloisField p 2)],
        Q₀ ≤ Fintype.card (GaloisField p 2) ∧
        Odd (Fintype.card (GaloisField p 2)) ∧
        ¬ ∃ E : Finset (GaloisField p 2 × GaloisField p 2),
          (E.card : ℝ) =
            (Fintype.card (GaloisField p 2) : ℝ) ^ ((3 : ℝ) / 2 - ((1 / 4 : ℚ) : ℝ)) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 Q₀)
  have hp_ne_two : p ≠ 2 := by omega
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hnat_card : Nat.card (GaloisField p 2) = p ^ 2 := GaloisField.card p 2 (by decide)
  have hQ₀_le : Q₀ ≤ p ^ 2 := by
    have hQp : Q₀ ≤ p := (le_max_right 3 Q₀).trans hp_ge
    calc Q₀ ≤ p := hQp
      _ ≤ p * p := Nat.le_mul_self p
      _ = p ^ 2 := (sq p).symm
  have hodd : Odd (p ^ 2) := (hp_prime.odd_of_ne_two hp_ne_two).pow
  have hchar : ringChar (GaloisField p 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 2) p]
    exact hp_ne_two
  refine ⟨p, inferInstance, hp_ne_two, hnat_card ▸ hQ₀_le, hnat_card ▸ hodd, hchar,
    fun [Fintype _] ↦ ?_⟩
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hnat_card]
  exact ⟨hcard ▸ hQ₀_le, hcard ▸ hodd,
    not_exists_card_eq_rpow_three_halves_sub_quarter_galoisField_two⟩

/-- Closed refutation of the literal universal-in-`q` statement over all sufficiently large odd
characteristic finite fields `F`: evaluating at `ε = 1 / 4` and `F = GaloisField p 2` shows that
`|E| = |F| ^ (3 / 2 - ε)` cannot hold for all sufficiently large odd-characteristic finite fields
`F`. -/
theorem not_forall_eps_eventually_odd_field_exists_card_eq_rpow :
    ¬ ∀ ε : ℚ, 0 < ε → ε < 1 / 2 →
      ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        Q₀ ≤ Fintype.card F → ringChar F ≠ 2 →
          ∃ E : Finset (F × F),
            (E.card : ℝ) = (Fintype.card F : ℝ) ^ ((3 : ℝ) / 2 - (ε : ℝ)) := by
  intro hall
  obtain ⟨Q₀, hQ₀⟩ := hall (1 / 4 : ℚ) (by norm_num) (by norm_num)
  obtain ⟨p, hp_fact, _, _, _, hchar, hinst⟩ :=
    exists_odd_primePower_gt_not_exists_card_eq_rpow Q₀
  let _ : Fintype (GaloisField p 2) := Fintype.ofFinite (GaloisField p 2)
  let _ : DecidableEq (GaloisField p 2) := Classical.decEq _
  obtain ⟨hcard_ge, _, hno⟩ := hinst
  exact hno (hQ₀ (GaloisField p 2) hcard_ge hchar)

end ExponentThreeHalvesSharpness

/-! ### 3. Exact prime-power sharpness for the vertical-slice lower bound -/

section ExactSliceSharpness

/-- Exact prime-power sharpness of the vertical-slice parabolic distance bound: for any rational
`ε ∈ (0, 1)`, any integer `k ≥ 2` with `1 / (1 - ε) ≤ k ≤ 2 / (1 - ε)`, any odd prime `p`, any
positive integer `m` such that `(1 / 2) * (1 - ε) * k * m` is an integer, and any finite field `F`
of cardinality `q = p ^ (k * m)`, `F` has odd cardinality and characteristic `≠ 2`, and there
exists `E ⊆ F × F` satisfying `K_E = q ^ (1 - ε)`, `|E| = q ^ (3 / 2 - 3 * ε / 2)`,
`|E| = q * K_E ^ (1 / 2) / q ^ ε`, and `|Δ_P(E)| = q ^ (1 - ε)`. -/
theorem exists_primePowerExactSharpness
    {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {k : ℕ} (hk2 : 2 ≤ k)
    (hk_lo : 1 / (1 - (ε : ℝ)) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ 2 / (1 - (ε : ℝ)))
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {m : ℕ} (hm : 0 < m)
    (hm_int : ∃ d : ℤ, (d : ℝ) = (1 / 2 : ℝ) * (1 - (ε : ℝ)) * (k : ℝ) * (m : ℝ))
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = p ^ (k * m)) :
    Odd (Fintype.card F) ∧
      ringChar F ≠ 2 ∧
      ∃ E : Finset (F × F),
        let q : ℝ := (Fintype.card F : ℝ)
        (maxVerticalSlice E : ℝ) = q ^ (1 - (ε : ℝ)) ∧
        (E.card : ℝ) = q ^ ((3 : ℝ) / 2 - 3 * (ε : ℝ) / 2) ∧
        (E.card : ℝ) = q * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / q ^ (ε : ℝ) ∧
        ((parabolicDistSet E).card : ℝ) = q ^ (1 - (ε : ℝ)) ∧
        ((parabolicDistSet E).card : ℝ) / q = q ^ (-(ε : ℝ)) := by
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < k * m := Nat.mul_pos hk_pos hm
  rcases odd_card_and_ringChar_ne_two_of_card_eq_pow hp hq with ⟨hodd, hchar⟩
  rcases hm_int with ⟨d, hd⟩
  have hε₀R : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε₀
  have hε₁R : (ε : ℝ) < 1 := by exact_mod_cast hε₁
  have h1sub_pos : (0 : ℝ) < 1 - (ε : ℝ) := by linarith
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_mul_lo : 1 ≤ (1 - (ε : ℝ)) * (k : ℝ) := by
    have := (div_le_iff₀ h1sub_pos).mp hk_lo
    linarith
  have hk_mul_hi : (1 - (ε : ℝ)) * (k : ℝ) ≤ 2 := by
    have := (le_div_iff₀ h1sub_pos).mp hk_hi
    linarith
  have hd_posR : (0 : ℝ) < (d : ℝ) := by
    rw [hd]
    positivity
  have hd_pos : 0 < d := by exact_mod_cast hd_posR
  obtain ⟨d₁, rfl⟩ := Int.eq_ofNat_of_zero_le hd_pos.le
  have hd₁R : (d₁ : ℝ) = (1 / 2 : ℝ) * (1 - (ε : ℝ)) * (k : ℝ) * (m : ℝ) := by
    simpa using hd
  have hd₁_le_mR : (d₁ : ℝ) ≤ (m : ℝ) := by
    rw [hd₁R]
    nlinarith
  have hd₁_le_m : d₁ ≤ m := by exact_mod_cast hd₁_le_mR
  let d₂ : ℕ := 2 * d₁
  have hm_le_d₂R : (m : ℝ) ≤ (d₂ : ℝ) := by
    simp only [d₂]
    push_cast
    rw [hd₁R]
    nlinarith
  have hm_le_d₂ : m ≤ d₂ := by exact_mod_cast hm_le_d₂R
  have hd₂_lt_kmR : (d₂ : ℝ) < ((k * m : ℕ) : ℝ) := by
    simp only [d₂]
    push_cast
    rw [hd₁R]
    have hkm_pos : (0 : ℝ) < (k : ℝ) * (m : ℝ) := mul_pos hkR_pos hmR_pos
    nlinarith
  have hd₂_le_km : d₂ ≤ k * m := (Nat.cast_lt (α := ℝ).mp hd₂_lt_kmR).le
  obtain ⟨E, hE_card, hK_card, hΔ_card⟩ :=
    exists_product_parabolicDistSet_eq_pow hm hn_pos (dvd_mul_left m k)
      hd₁_le_m hm_le_d₂ hd₂_le_km hq
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pow : q = ((p ^ (k * m) : ℕ) : ℝ) := congrArg (Nat.cast (R := ℝ)) hq
  have hK_eq : (maxVerticalSlice E : ℝ) = q ^ (1 - (ε : ℝ)) := by
    rw [hK_card]
    refine nat_pow_eq_rpow_of_card_eq_pow hq_pow ?_
    simp only [d₂]
    push_cast
    rw [hd₁R]
    ring
  have hE_eq : (E.card : ℝ) = q ^ ((3 : ℝ) / 2 - 3 * (ε : ℝ) / 2) := by
    rw [hE_card]
    refine nat_pow_eq_rpow_of_card_eq_pow hq_pow ?_
    simp only [d₂]
    push_cast
    rw [hd₁R]
    ring
  have hE_slice_rel :
      (E.card : ℝ) = q * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / q ^ (ε : ℝ) := by
    calc (E.card : ℝ)
        = q ^ ((3 : ℝ) / 2 - 3 * (ε : ℝ) / 2) := hE_eq
      _ = q ^ ((1 : ℝ) + (1 - (ε : ℝ)) * ((1 : ℝ) / 2) - (ε : ℝ)) := by congr 1; ring
      _ = q ^ ((1 : ℝ) + (1 - (ε : ℝ)) * ((1 : ℝ) / 2)) / q ^ (ε : ℝ) :=
          Real.rpow_sub hq_pos _ _
      _ = (q ^ (1 : ℝ) * q ^ ((1 - (ε : ℝ)) * ((1 : ℝ) / 2))) / q ^ (ε : ℝ) := by
          rw [Real.rpow_add hq_pos]
      _ = q * (q ^ (1 - (ε : ℝ))) ^ ((1 : ℝ) / 2) / q ^ (ε : ℝ) := by
          rw [Real.rpow_one, Real.rpow_mul hq_pos.le]
      _ = q * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / q ^ (ε : ℝ) := by rw [hK_eq]
  have hΔ_eq : ((parabolicDistSet E).card : ℝ) = q ^ (1 - (ε : ℝ)) := by
    rw [hΔ_card, ← hK_card]
    exact hK_eq
  have hΔ_div : ((parabolicDistSet E).card : ℝ) / q = q ^ (-(ε : ℝ)) := by
    calc ((parabolicDistSet E).card : ℝ) / q
        = q ^ (1 - (ε : ℝ)) / q ^ (1 : ℝ) := by rw [hΔ_eq, Real.rpow_one]
      _ = q ^ ((1 - (ε : ℝ)) - 1) := (Real.rpow_sub hq_pos _ _).symm
      _ = q ^ (-(ε : ℝ)) := by congr 1; ring
  exact ⟨hodd, hchar, E, hK_eq, hE_eq, hE_slice_rel, hΔ_eq, hΔ_div⟩

/-- Joint parameter and intended-domain non-vacuity theorem for exact slice sharpness: for every
rational `ε ∈ (0, 1)`, every `δ > 0`, every threshold `Q₀ : ℕ`, and every odd prime `p`, there
exist `k, m : ℕ` simultaneously satisfying all parameter hypotheses (`2 ≤ k`,
`1 / (1 - ε) ≤ k ≤ 2 / (1 - ε)`, `0 < m`, `(1 / 2) * (1 - ε) * k * m ∈ ℤ`) such that
`GaloisField p (k * m)` has odd cardinality `≥ Q₀` and characteristic `≠ 2`, and carries a planar
set `E` achieving all four exact identities together with `|Δ_P(E)| ≤ δ * q`. -/
theorem exists_params_and_set_primePowerExactSharpness
    {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {δ : ℝ} (hδ : 0 < δ) (Q₀ : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ (k m : ℕ),
      2 ≤ k ∧
      1 / (1 - (ε : ℝ)) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ 2 / (1 - (ε : ℝ)) ∧
      0 < m ∧
      (∃ d : ℤ, (d : ℝ) = (1 / 2 : ℝ) * (1 - (ε : ℝ)) * (k : ℝ) * (m : ℝ)) ∧
      Q₀ ≤ Nat.card (GaloisField p (k * m)) ∧
      Odd (Nat.card (GaloisField p (k * m))) ∧
      ringChar (GaloisField p (k * m)) ≠ 2 ∧
      ∀ [Fintype (GaloisField p (k * m))] [DecidableEq (GaloisField p (k * m))],
        let q : ℝ := (Fintype.card (GaloisField p (k * m)) : ℝ)
        Q₀ ≤ Fintype.card (GaloisField p (k * m)) ∧
        Odd (Fintype.card (GaloisField p (k * m))) ∧
        ∃ E : Finset (GaloisField p (k * m) × GaloisField p (k * m)),
          (maxVerticalSlice E : ℝ) = q ^ (1 - (ε : ℝ)) ∧
          (E.card : ℝ) = q ^ ((3 : ℝ) / 2 - 3 * (ε : ℝ) / 2) ∧
          (E.card : ℝ) = q * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / q ^ (ε : ℝ) ∧
          ((parabolicDistSet E).card : ℝ) = q ^ (1 - (ε : ℝ)) ∧
          ((parabolicDistSet E).card : ℝ) / q = q ^ (-(ε : ℝ)) ∧
          ((parabolicDistSet E).card : ℝ) ≤ δ * q := by
  have hp_prime : p.Prime := Fact.out
  have hε₀R : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε₀
  have hε₁R : (ε : ℝ) < 1 := by exact_mod_cast hε₁
  have h1sub_pos : (0 : ℝ) < 1 - (ε : ℝ) := by linarith
  have h1sub_lt_one : 1 - (ε : ℝ) < 1 := by linarith
  have hone_lt_inv : (1 : ℝ) < 1 / (1 - (ε : ℝ)) :=
    (one_lt_div h1sub_pos).mpr h1sub_lt_one
  let k : ℕ := ⌈1 / (1 - (ε : ℝ))⌉₊
  have hk_lo : 1 / (1 - (ε : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_gt_oneR : (1 : ℝ) < (k : ℝ) := hone_lt_inv.trans_le hk_lo
  have hk_gt_one : 1 < k := by exact_mod_cast hk_gt_oneR
  have hk2 : 2 ≤ k := by omega
  have hk_hi : (k : ℝ) ≤ 2 / (1 - (ε : ℝ)) := by
    have hlt_add_one : (k : ℝ) < 1 / (1 - (ε : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg zero_le_one h1sub_pos.le)
    calc (k : ℝ) ≤ 1 / (1 - (ε : ℝ)) + 1 := hlt_add_one.le
      _ ≤ 1 / (1 - (ε : ℝ)) + 1 / (1 - (ε : ℝ)) := by linarith
      _ = 2 / (1 - (ε : ℝ)) := by ring
  have hden_pos : 0 < ε.den := ε.den_pos
  have hnum_posR : (0 : ℝ) < (ε.num : ℝ) := by
    rw [Rat.cast_def] at hε₀R
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hden_pos)).mp hε₀R
  have hnum_pos : 0 < ε.num := by exact_mod_cast hnum_posR
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum_pos.le
  have ha_pos : 0 < a := by omega
  let b : ℕ := ε.den
  let t : ℕ := max 1 (max Q₀ ⌈δ⁻¹⌉₊)
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have ht_ge_Q₀ : Q₀ ≤ t := (le_max_left Q₀ _).trans (le_max_right 1 _)
  have ht_ge_ceil : ⌈δ⁻¹⌉₊ ≤ t := (le_max_right Q₀ _).trans (le_max_right 1 _)
  let m : ℕ := 2 * b * t
  have hm_pos : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) hden_pos) ht_pos
  have hkm_pos : 0 < k * m := Nat.mul_pos (by omega) hm_pos
  have hε_eq : (ε : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ha]
    push_cast
    rfl
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hm_int : ∃ d : ℤ, (d : ℝ) = (1 / 2 : ℝ) * (1 - (ε : ℝ)) * (k : ℝ) * (m : ℝ) := by
    refine ⟨((b : ℤ) - (a : ℤ)) * (k : ℤ) * (t : ℤ), ?_⟩
    rw [hε_eq]
    simp only [m]
    push_cast
    field_simp [hb_ne]
  have hnat_card : Nat.card (GaloisField p (k * m)) = p ^ (k * m) :=
    GaloisField.card p (k * m) hkm_pos.ne'
  have ht_le_km : t ≤ k * m := by
    calc t = 1 * (1 * t) := by ring
      _ ≤ k * (2 * b * t) :=
          Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul_right t (Nat.mul_pos (by decide) hden_pos))
  have hQ₀_le_pow : Q₀ ≤ p ^ (k * m) := by
    calc Q₀ ≤ t := ht_ge_Q₀
      _ ≤ k * m := ht_le_km
      _ ≤ 2 ^ (k * m) := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ p ^ (k * m) := Nat.pow_le_pow_left hp_prime.two_le (k * m)
  have hodd_pow : Odd (p ^ (k * m)) := (hp_prime.odd_of_ne_two hp).pow
  have hchar : ringChar (GaloisField p (k * m)) ≠ 2 := by
    rw [ringChar.eq (GaloisField p (k * m)) p]
    exact hp
  refine ⟨k, m, hk2, hk_lo, hk_hi, hm_pos, hm_int, hnat_card ▸ hQ₀_le_pow, hnat_card ▸ hodd_pow,
    hchar, fun [Fintype _] [_] ↦ ?_⟩
  have hcard : Fintype.card (GaloisField p (k * m)) = p ^ (k * m) := by
    rw [← Nat.card_eq_fintype_card, hnat_card]
  rcases exists_primePowerExactSharpness hε₀ hε₁ hk2 hk_lo hk_hi hp hm_pos hm_int hcard with
    ⟨hoddF, _, E, hK_eq, hE_eq, hE_slice, hΔ_eq, hΔ_div⟩
  refine ⟨hcard ▸ hQ₀_le_pow, hoddF, E, hK_eq, hE_eq, hE_slice, hΔ_eq, hΔ_div, ?_⟩
  let q : ℝ := (Fintype.card (GaloisField p (k * m)) : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_eps : q ^ (ε : ℝ) = ((p ^ (2 * a * k * t) : ℕ) : ℝ) := by
    symm
    refine nat_pow_eq_rpow_of_card_eq_pow (congrArg (Nat.cast (R := ℝ)) hcard) ?_
    rw [hε_eq]
    simp only [m]
    push_cast
    field_simp [hb_ne]
  have ht_le_exp : t ≤ 2 * a * k * t := by
    have h1 : 1 ≤ 2 * a * k :=
      Nat.mul_pos (Nat.mul_pos (by decide) ha_pos) (by omega)
    calc t = 1 * t := (Nat.one_mul t).symm
      _ ≤ (2 * a * k) * t := Nat.mul_le_mul_right t h1
  have hpow_gt_inv : δ⁻¹ ≤ q ^ (ε : ℝ) := by
    calc δ⁻¹ ≤ (⌈δ⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (t : ℝ) := by exact_mod_cast ht_ge_ceil
      _ ≤ ((2 * a * k * t : ℕ) : ℝ) := by exact_mod_cast ht_le_exp
      _ ≤ ((2 ^ (2 * a * k * t) : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ ((p ^ (2 * a * k * t) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_left hp_prime.two_le (2 * a * k * t)
      _ = q ^ (ε : ℝ) := hq_eps.symm
  have hq_neg_eps : q ^ (-(ε : ℝ)) ≤ δ := by
    rw [Real.rpow_neg hq_pos.le]
    exact inv_le_of_inv_le₀ hδ hpow_gt_inv
  have hdiv_le : ((parabolicDistSet E).card : ℝ) / q ≤ δ := hΔ_div ▸ hq_neg_eps
  exact (div_le_iff₀ hq_pos).mp hdiv_le

/-- Existential finite-field non-vacuity witness for exact slice sharpness: for every rational
`ε ∈ (0, 1)`, every `δ > 0`, every threshold `Q₀ : ℕ`, and every odd prime `p`, there exist
parameters `k, m : ℕ` and an explicit finite field `F` (realized by `GaloisField p (k * m)`)
jointly satisfying all parameter hypotheses together with `E ⊆ F × F` achieving all four exact
sharpness identities and `|Δ_P(E)| ≤ δ * |F|`. -/
theorem exists_finiteField_primePowerExactSharpness
    {ε : ℚ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {δ : ℝ} (hδ : 0 < δ) (Q₀ : ℕ)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ (k m : ℕ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      2 ≤ k ∧
      1 / (1 - (ε : ℝ)) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ 2 / (1 - (ε : ℝ)) ∧
      0 < m ∧
      (∃ d : ℤ, (d : ℝ) = (1 / 2 : ℝ) * (1 - (ε : ℝ)) * (k : ℝ) * (m : ℝ)) ∧
      Fintype.card F = p ^ (k * m) ∧
      Q₀ ≤ Fintype.card F ∧
      Odd (Fintype.card F) ∧
      ringChar F ≠ 2 ∧
      ∃ E : Finset (F × F),
        let q : ℝ := (Fintype.card F : ℝ)
        (maxVerticalSlice E : ℝ) = q ^ (1 - (ε : ℝ)) ∧
        (E.card : ℝ) = q ^ ((3 : ℝ) / 2 - 3 * (ε : ℝ) / 2) ∧
        (E.card : ℝ) = q * (maxVerticalSlice E : ℝ) ^ ((1 : ℝ) / 2) / q ^ (ε : ℝ) ∧
        ((parabolicDistSet E).card : ℝ) = q ^ (1 - (ε : ℝ)) ∧
        ((parabolicDistSet E).card : ℝ) / q = q ^ (-(ε : ℝ)) ∧
        ((parabolicDistSet E).card : ℝ) ≤ δ * q := by
  obtain ⟨k, m, hk2, hk_lo, hk_hi, hm_pos, hm_int, _, _, hchar, hinst⟩ :=
    exists_params_and_set_primePowerExactSharpness hε₀ hε₁ hδ Q₀ hp
  let _ : Fintype (GaloisField p (k * m)) := Fintype.ofFinite (GaloisField p (k * m))
  let _ : DecidableEq (GaloisField p (k * m)) := Classical.decEq _
  have hkm_pos : 0 < k * m := Nat.mul_pos (by omega) hm_pos
  have hcard : Fintype.card (GaloisField p (k * m)) = p ^ (k * m) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (k * m) hkm_pos.ne']
  obtain ⟨hQ₀, hodd, E, hK_eq, hE_eq, hE_slice, hΔ_eq, hΔ_div, hδ_le⟩ := hinst
  exact ⟨k, m, GaloisField p (k * m), inferInstance, inferInstance, inferInstance,
    hk2, hk_lo, hk_hi, hm_pos, hm_int, hcard, hQ₀, hodd, hchar,
    E, hK_eq, hE_eq, hE_slice, hΔ_eq, hΔ_div, hδ_le⟩

end ExactSliceSharpness

end Papers.arxiv_2603_21292
