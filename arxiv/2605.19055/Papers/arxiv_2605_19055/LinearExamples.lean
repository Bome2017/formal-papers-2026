module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, "Super-linear Lower Bounds for CSP
   Non-Redundancy via Shrinking Instances", arXiv:2605.19055 (v2),
   https://arxiv.org/abs/2605.19055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2605_19055.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Section 1 and Section 2 Linear Upper Bounds, Balancedness, and Substructure Examples

Formalization of the concrete predicates, linear upper bounds, balanced Boolean predicates,
and substructure gadget examples from Sections 1 and 2 of Joshua Brakensiek, Venkatesan
Guruswami, Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, *"Super-linear Lower
Bounds for CSP Non-Redundancy via Shrinking Instances"* (`arXiv:2605.19055v2`).

## Main declarations

- `eqPred`, `nrd_eqPred`: exact non-redundancy `n - 1` of binary equality.
- `affineSubspacePred`, `nrd_affineSubspacePred_le`, `nrd_affineSubspacePred_le_of_pos`,
  `nrd_affineSubspacePred_le_of_arity_pos`, `nrd_linearSubspacePred_le`: linear upper bounds
  `≤ n + 1` and sharp `≤ n` for affine and homogeneous linear subspaces over a field.
- `oneInThreePred`, `nrd_oneInThreePred_le`: 1-in-3 SAT predicate and its `≤ n` upper bound.
- `IsBalancedBoolean`, `isBalancedBoolean_oneInThreePred`, `orPred`,
  `not_isBalancedBoolean_orPred_two`, `choose_le_nrd_orPred`, `choose_two_le_nrd_orPred_two`:
  balanced Boolean predicates and polynomial lower bounds for `k`-ary OR.
- `eqAPred`, `isSubstructure_eqA`, `nrd_eqAPred_lower_bound`: 4-ary predicate from `\label{eq:A}`,
  its `OR₂`-substructure, and its quadratic non-redundancy lower bound.
- `threeLinStarPred`, `threeLinStarSupPred`, `threeLinStarPred_subset_sup`,
  `isSubstructure_threeLinStar`, `isSubstructure_threeLinStar_univ`: punctured ternary linear
  predicate over `ZMod 3` from `\label{eq:B}` and `\label{remark:3LIN*}` and its `OR₃`-substructure.

## Source correspondence

- Section 1 (linear upper bounds): `nrd_eqPred`, `nrd_affineSubspacePred_le`,
  `nrd_affineSubspacePred_le_of_pos`, `nrd_affineSubspacePred_le_of_arity_pos`,
  `nrd_linearSubspacePred_le`, `nrd_oneInThreePred_le`
- `\label{def:balance}` (Section 1): `IsBalancedBoolean`, `isBalancedBoolean_oneInThreePred`,
  `not_isBalancedBoolean_orPred_two`
- `\label{eq:A}` (Section 1): `eqAPred`, `isSubstructure_eqA`, `nrd_eqAPred_lower_bound`
- `\label{eq:B}` (Section 1) and `\label{remark:3LIN*}` (Section 2): `threeLinStarPred`,
  `threeLinStarSupPred`, `isSubstructure_threeLinStar`, `isSubstructure_threeLinStar_univ`
-/

public section

namespace Papers.arxiv_2605_19055

/-! ### Section 1 Examples and Balanced Boolean Predicates -/

private lemma card_le_of_functional_pairing {K V α : Type*} [Field K] [Fintype V]
    (s : Finset α) (w : s → (V → K))
    (hsep : ∀ e₀ : s, ∃ φ : V → K,
      (∀ e : s, e ≠ e₀ → ∑ v : V, w e v * φ v = 0) ∧
      ∑ v : V, w e₀ v * φ v ≠ 0) :
    s.card ≤ Fintype.card V := by
  have hli : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc e₀
    obtain ⟨φ, hφ_other, hφ_self⟩ := hsep e₀
    have hsum : ∑ e : s, c e * (∑ v : V, w e v * φ v) = 0 := by
      calc
        ∑ e : s, c e * (∑ v : V, w e v * φ v)
            = ∑ e : s, ∑ v : V, (c e • w e) v * φ v :=
              Finset.sum_congr rfl fun e _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_assoc]
        _ = ∑ v : V, (∑ e : s, c e • w e) v * φ v := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_apply, Finset.sum_mul]
        _ = ∑ v : V, (0 : V → K) v * φ v := by simp only [hc]
        _ = 0 := by simp
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by rw [hφ_other e hne, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ e₀) hnot)] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hφ_self
  simpa [Module.finrank_pi] using hli.fintype_card_le_finrank

/-- The binary equality predicate `{(a, b) ∈ D^2 | a = b}`. -/
@[expose] def eqPred (D : Type*) : Set (Fin 2 → D) := {x | x 0 = x 1}

/-- Definitional unfolding of `eqPred`. -/
theorem eqPred_def (D : Type*) : eqPred D = {x : Fin 2 → D | x 0 = x 1} := rfl

/-- Membership characterization for `eqPred`. -/
@[simp]
theorem mem_eqPred_iff {D : Type*} {x : Fin 2 → D} : x ∈ eqPred D ↔ x 0 = x 1 := Iff.rfl

/-- For any finite domain `D` with at least two elements and `n ≥ 1`, `nrd (eqPred D) n = n - 1`. -/
theorem nrd_eqPred (D : Type*) [Fintype D] (hD : 1 < Fintype.card D) (n : ℕ) (hn : 1 ≤ n) :
    nrd (eqPred D) n = n - 1 := by
  classical
  let v₀ : Fin n := ⟨0, hn⟩
  apply le_antisymm
  · apply nrd_le_of_forall
    intro H hH
    let s : Finset (Option H.edges) := Finset.univ
    let w : s → (Fin n → ℚ) := fun opt ↦ match opt.1 with
      | none => Pi.single v₀ 1
      | some e => Pi.single (e.1 0) 1 - Pi.single (e.1 1) 1
    have hdot : ∀ (u₀ : Fin n) (φ : Fin n → ℚ),
        ∑ u : Fin n, (Pi.single u₀ (1 : ℚ) : Fin n → ℚ) u * φ u = φ u₀ := fun u₀ φ ↦ by
      rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ by simp [Pi.single_eq_of_ne hu])
        (fun hnot ↦ absurd (Finset.mem_univ u₀) hnot)]
      simp
    have hle := card_le_of_functional_pairing s w fun opt₀ ↦ by
      rcases opt₀ with ⟨_ | e₀, _⟩
      · refine ⟨fun _ ↦ 1, ?_, by dsimp only [w]; rw [hdot]; exact one_ne_zero⟩
        rintro ⟨_ | e, _⟩ hne
        · exact absurd rfl hne
        · dsimp only [w]; simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hdot, sub_self]
      · obtain ⟨ψ, hother, hself⟩ := (isNonRedundant_iff (eqPred D) H).mp hH e₀.1 e₀.2
        let χ : Fin n → ℚ := fun u ↦ if ψ u = ψ (e₀.1 0) then 1 else 0
        refine ⟨fun u ↦ χ u - χ v₀, ?_, ?_⟩
        · rintro ⟨_ | e, _⟩ hne
          · dsimp only [w]; rw [hdot]; ring
          · dsimp only [w]; simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hdot]
            have heq : ψ (e.1 0) = ψ (e.1 1) :=
              hother e.1 e.2 (fun hval ↦ hne (Subtype.ext (congrArg some (Subtype.ext hval))))
            exact sub_eq_zero.mpr (by simp [χ, heq])
        · dsimp only [w]; simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hdot]
          have hne_ψ : ψ (e₀.1 1) ≠ ψ (e₀.1 0) := fun h ↦ hself (mem_eqPred_iff.mpr h.symm)
          have hχ₀ : χ (e₀.1 0) = 1 := by simp [χ]
          have hχ₁ : χ (e₀.1 1) = 0 := by simp [χ, hne_ψ]
          linarith
    simp only [s, Finset.card_univ, Fintype.card_option, Fintype.card_coe, Fintype.card_fin] at hle
    omega
  · obtain ⟨d₀, d₁, hd_ne⟩ := Fintype.exists_pair_of_one_lt_card hD
    let rest : Finset (Fin n) := Finset.univ.erase v₀
    let edge : rest → Fin 2 → Fin n := fun u ↦ ![v₀, u.1]
    have hedge_inj : Function.Injective edge := fun u₁ u₂ h ↦ Subtype.ext <| by
      simpa [edge] using congr_fun h 1
    let H : UniformHypergraph (Fin 2) (Fin n) := { edges := Finset.univ.image edge }
    have hcard : H.edges.card = n - 1 := by
      rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    have hnr : IsNonRedundant (eqPred D) H := by
      rw [isNonRedundant_iff]
      intro e he
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp he
      have hv₀_ne : v₀ ≠ u.1 := Ne.symm (Finset.mem_erase.mp u.2).1
      refine ⟨fun w ↦ if w = u.1 then d₁ else d₀, fun e' he' hne ↦ ?_, ?_⟩
      · obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp he'
        have hu' : u'.1 ≠ u.1 := fun heq ↦ hne (congrArg edge (Subtype.ext heq))
        simp [edge, hv₀_ne, hu']
      · simp [edge, hv₀_ne, hd_ne]
    exact hcard ▸ le_nrd_of_fin hnr

/-- The affine subspace predicate `{x ∈ K^r | A x = b}` defined by a matrix `A` and vector `b`. -/
@[expose] def affineSubspacePred {K : Type*} [Semiring K] {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) K) (b : Fin m → K) : Set (Fin r → K) :=
  {x | A.mulVec x = b}

/-- Definitional unfolding of `affineSubspacePred`. -/
theorem affineSubspacePred_def {K : Type*} [Semiring K] {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) K) (b : Fin m → K) :
    affineSubspacePred A b = {x : Fin r → K | A.mulVec x = b} := rfl

/-- Membership characterization for `affineSubspacePred`. -/
@[simp]
theorem mem_affineSubspacePred_iff {K : Type*} [Semiring K] {m r : ℕ}
    {A : Matrix (Fin m) (Fin r) K} {b : Fin m → K} {x : Fin r → K} :
    x ∈ affineSubspacePred A b ↔ A.mulVec x = b := Iff.rfl

private lemma exists_row_witness {K : Type*} [Field K] {m r n : ℕ}
    {A : Matrix (Fin m) (Fin r) K} {b : Fin m → K}
    {H : UniformHypergraph (Fin r) (Fin n)} (hH : IsNonRedundant (affineSubspacePred A b) H) :
    ∃ (ψ : H.edges → Fin n → K) (row : H.edges → Fin m),
      (∀ (e₀ e : H.edges), e ≠ e₀ → A.mulVec (ψ e₀ ∘ e.1) = b) ∧
      (∀ e₀ : H.edges, (A.mulVec (ψ e₀ ∘ e₀.1)) (row e₀) ≠ b (row e₀)) := by
  classical
  have hex : ∀ e : H.edges, ∃ (ψ : Fin n → K) (i : Fin m),
      (∀ e' ∈ H.edges, e' ≠ e.1 → A.mulVec (ψ ∘ e') = b) ∧
      (A.mulVec (ψ ∘ e.1)) i ≠ b i := fun e ↦ by
    obtain ⟨ψ, hother, hself⟩ := (isNonRedundant_iff (affineSubspacePred A b) H).mp hH e.1 e.2
    obtain ⟨i, hi⟩ : ∃ i : Fin m, (A.mulVec (ψ ∘ e.1)) i ≠ b i := by
      by_contra hall; push Not at hall; exact hself (funext hall)
    exact ⟨ψ, i, hother, hi⟩
  exact ⟨fun e ↦ (hex e).choose, fun e ↦ (hex e).choose_spec.choose,
    fun e₀ e hne ↦ (hex e₀).choose_spec.choose_spec.1 e.1 e.2 (fun hval ↦ hne (Subtype.ext hval)),
    fun e₀ ↦ (hex e₀).choose_spec.choose_spec.2⟩

private lemma mulVec_comp_eq_sum {K : Type*} [CommRing K] {m r n : ℕ}
    (A : Matrix (Fin m) (Fin r) K) (i : Fin m) (e : Fin r → Fin n) (f : Fin n → K) :
    ∑ u : Fin n, (∑ j : Fin r, if e j = u then A i j else 0) * f u = (A.mulVec (f ∘ e)) i := by
  simp only [Finset.sum_mul, Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (e j) (fun u _ hu ↦ by simp [hu.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
  simp

/-- Over any field `K`, an affine subspace predicate satisfies
`nrd (affineSubspacePred A b) n ≤ n + 1`. -/
theorem nrd_affineSubspacePred_le {K : Type*} [Field K] {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) K) (b : Fin m → K) (n : ℕ) :
    nrd (affineSubspacePred A b) n ≤ n + 1 := by
  classical
  apply nrd_le_of_forall
  intro H hH
  obtain ⟨ψ, row, hother, hself⟩ := exists_row_witness hH
  let w : H.edges.attach → (Fin n ⊕ Unit → K) := fun e ↦
    Sum.elim (fun u ↦ ∑ j : Fin r, if e.1.1 j = u then A (row e.1) j else 0)
      (fun _ ↦ -b (row e.1))
  have hdot : ∀ (e : H.edges.attach) (f : Fin n → K),
      ∑ z : Fin n ⊕ Unit, w e z * Sum.elim f (fun _ ↦ (1 : K)) z =
        (A.mulVec (f ∘ e.1.1)) (row e.1) - b (row e.1) := fun e f ↦ by
    rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, mul_one, mulVec_comp_eq_sum]
    ring
  simpa using card_le_of_functional_pairing H.edges.attach w fun e₀ ↦
    ⟨Sum.elim (ψ e₀.1) (fun _ ↦ 1),
      fun e hne ↦ by
        rw [hdot, congr_fun (hother e₀.1 e.1 (fun h ↦ hne (Subtype.ext h))) (row e.1), sub_self],
      by rw [hdot]; exact sub_ne_zero.mpr (hself e₀.1)⟩

private lemma mulVec_linear_comb_eval {K : Type*} [CommRing K] {m r n N : ℕ}
    (A : Matrix (Fin m) (Fin r) K) (b : Fin m → K)
    (e : Fin N → Fin r → Fin n) (ψ : Fin N → Fin n → K)
    (hother : ∀ k k', k' ≠ k → A.mulVec (ψ k ∘ e k') = b)
    (d : Fin N → K) (ℓ : Fin N) (i : Fin m) :
    (A.mulVec ((∑ k, d k • ψ k) ∘ e ℓ)) i =
      (∑ k, d k) * b i + d ℓ * ((A.mulVec (ψ ℓ ∘ e ℓ)) i - b i) := by
  calc
    (A.mulVec ((∑ k, d k • ψ k) ∘ e ℓ)) i
        = ∑ j : Fin r, A i j * ∑ k : Fin N, d k * ψ k (e ℓ j) := by
          simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = ∑ k : Fin N, d k * (A.mulVec (ψ k ∘ e ℓ)) i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = d ℓ * (A.mulVec (ψ ℓ ∘ e ℓ)) i +
          ∑ k ∈ Finset.univ.erase ℓ, d k * (A.mulVec (ψ k ∘ e ℓ)) i :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)).symm
    _ = d ℓ * (A.mulVec (ψ ℓ ∘ e ℓ)) i + ∑ k ∈ Finset.univ.erase ℓ, d k * b i := by
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [congr_fun (hother k ℓ (Finset.ne_of_mem_erase hk).symm) i]
    _ = d ℓ * (A.mulVec (ψ ℓ ∘ e ℓ)) i + (∑ k ∈ Finset.univ.erase ℓ, d k) * b i := by
          rw [Finset.sum_mul]
    _ = d ℓ * (A.mulVec (ψ ℓ ∘ e ℓ)) i + ((∑ k, d k) - d ℓ) * b i := by
          have hsum : d ℓ + ∑ k ∈ Finset.univ.erase ℓ, d k = ∑ k, d k :=
            Finset.add_sum_erase Finset.univ d (Finset.mem_univ ℓ)
          rw [eq_sub_of_add_eq' hsum]
    _ = (∑ k, d k) * b i + d ℓ * ((A.mulVec (ψ ℓ ∘ e ℓ)) i - b i) := by ring

/-- Over any field `K` and for `1 ≤ n`, an affine subspace predicate satisfies
`nrd (affineSubspacePred A b) n ≤ n`. -/
theorem nrd_affineSubspacePred_le_of_pos {K : Type*} [Field K] {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) K) (b : Fin m → K) {n : ℕ} (hn : 1 ≤ n) :
    nrd (affineSubspacePred A b) n ≤ n := by
  classical
  apply nrd_le_of_forall
  intro H hH
  by_contra! hgt
  have hle_card : n + 1 ≤ H.edges.card := hgt
  let eqv := H.edges.equivFin
  let edgeOf : Fin (n + 1) → H.edges := fun k ↦ eqv.symm (Fin.castLE hle_card k)
  have hedge_inj : Function.Injective edgeOf := fun _ _ h ↦
    Fin.castLE_injective hle_card (eqv.symm.injective h)
  let e : Fin (n + 1) → Fin r → Fin n := fun k ↦ (edgeOf k).1
  have he_mem : ∀ k, e k ∈ H.edges := fun k ↦ (edgeOf k).2
  have he_inj : Function.Injective e := fun k₁ k₂ h ↦ hedge_inj (Subtype.ext h)
  have hex : ∀ k : Fin (n + 1), ∃ ψ : Fin n → K,
      (∀ k', k' ≠ k → A.mulVec (ψ ∘ e k') = b) ∧ A.mulVec (ψ ∘ e k) ≠ b := fun k ↦ by
    obtain ⟨ψ, hother, hself⟩ :=
      (isNonRedundant_iff (affineSubspacePred A b) H).mp hH (e k) (he_mem k)
    exact ⟨ψ, fun k' hne ↦ hother (e k') (he_mem k') (fun heq ↦ hne (he_inj heq)), hself⟩
  let ψ : Fin (n + 1) → Fin n → K := fun k ↦ (hex k).choose
  have hother : ∀ k k', k' ≠ k → A.mulVec (ψ k ∘ e k') = b :=
    fun k k' hne ↦ (hex k).choose_spec.1 k' hne
  have hself : ∀ k, A.mulVec (ψ k ∘ e k) ≠ b :=
    fun k ↦ (hex k).choose_spec.2
  have hnot_li : ¬ LinearIndependent K ψ := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp at hcard
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hc_sum, k₀, hc_ne⟩ := hnot_li
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, (A.mulVec (ψ k₀ ∘ e k₀)) i ≠ b i := by
    by_contra hall; push Not at hall; exact hself k₀ (funext hall)
  let Δ : Fin (n + 1) → K := fun ℓ ↦ (A.mulVec (ψ ℓ ∘ e ℓ)) i₀ - b i₀
  let C : K := ∑ k : Fin (n + 1), c k
  have hrel_c : ∀ ℓ : Fin (n + 1), 0 = C * b i₀ + c ℓ * Δ ℓ := fun ℓ ↦ by
    have hzero : (A.mulVec ((∑ k, c k • ψ k) ∘ e ℓ)) i₀ = 0 := by
      rw [hc_sum]
      simp [Matrix.mulVec, dotProduct]
    rw [mulVec_linear_comb_eval A b e ψ hother c ℓ i₀] at hzero
    exact hzero.symm
  have hΔk₀ : Δ k₀ ≠ 0 := sub_ne_zero.mpr hi₀
  have hCb_ne : C * b i₀ ≠ 0 := by
    have h0 := hrel_c k₀
    have hmul : c k₀ * Δ k₀ ≠ 0 := mul_ne_zero hc_ne hΔk₀
    intro hCb
    rw [hCb, zero_add] at h0
    exact hmul h0.symm
  have hΔ_ne : ∀ ℓ : Fin (n + 1), Δ ℓ ≠ 0 := fun ℓ hΔ ↦ by
    have h0 := hrel_c ℓ
    rw [hΔ, mul_zero, add_zero] at h0
    exact hCb_ne h0.symm
  have hc_eq : ∀ ℓ : Fin (n + 1), c ℓ = -(C * b i₀) * (Δ ℓ)⁻¹ := fun ℓ ↦ by
    have h0 := hrel_c ℓ
    have hmul : c ℓ * Δ ℓ = -(C * b i₀) := eq_neg_of_add_eq_zero_right h0.symm
    calc
      c ℓ = (c ℓ * Δ ℓ) * (Δ ℓ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (hΔ_ne ℓ), mul_one]
      _ = -(C * b i₀) * (Δ ℓ)⁻¹ := by rw [hmul]
  have hC_ne : C ≠ 0 := left_ne_zero_of_mul hCb_ne
  have hsum_inv_ne : (∑ ℓ : Fin (n + 1), (Δ ℓ)⁻¹) ≠ 0 := by
    have hC_eq : C = -(C * b i₀) * ∑ ℓ : Fin (n + 1), (Δ ℓ)⁻¹ := by
      calc
        C = ∑ ℓ : Fin (n + 1), c ℓ := rfl
        _ = ∑ ℓ : Fin (n + 1), -(C * b i₀) * (Δ ℓ)⁻¹ :=
            Finset.sum_congr rfl fun ℓ _ ↦ hc_eq ℓ
        _ = -(C * b i₀) * ∑ ℓ : Fin (n + 1), (Δ ℓ)⁻¹ := (Finset.mul_sum _ _ _).symm
    intro hsum0
    rw [hsum0, mul_zero] at hC_eq
    exact hC_ne hC_eq
  let ones : Fin n → K := fun _ ↦ 1
  let v : Fin (n + 1) ⊕ Unit → (Fin n → K) × K :=
    Sum.elim (fun k ↦ (ψ k, (1 : K))) (fun _ ↦ (ones, (0 : K)))
  have hnot_li_v : ¬ LinearIndependent K v := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp [Module.finrank_prod] at hcard
  rw [Fintype.linearIndependent_iff] at hnot_li_v
  push Not at hnot_li_v
  obtain ⟨f, hf_sum, x₀, hf_ne⟩ := hnot_li_v
  let d : Fin (n + 1) → K := fun k ↦ f (Sum.inl k)
  let t : K := f (Sum.inr ())
  have hsum_split : ∑ x : Fin (n + 1) ⊕ Unit, f x • v x =
      (∑ k : Fin (n + 1), d k • (ψ k, (1 : K))) + t • (ones, (0 : K)) := by
    rw [Fintype.sum_sum_type]
    congr 1
    exact Fintype.sum_unique (fun u : Unit ↦ f (Sum.inr u) • v (Sum.inr u))
  rw [hsum_split] at hf_sum
  have hf_fst : (∑ k : Fin (n + 1), d k • ψ k) + t • ones = 0 := by
    have h := congrArg Prod.fst hf_sum
    simpa [Prod.fst_sum] using h
  have hf_snd : ∑ k : Fin (n + 1), d k = 0 := by
    have h := congrArg Prod.snd hf_sum
    simpa [Prod.snd_sum] using h
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_smul, add_zero] at hf_fst
    have hd0 : ∀ ℓ : Fin (n + 1), d ℓ = 0 := fun ℓ ↦ by
      have hzero : (A.mulVec ((∑ k, d k • ψ k) ∘ e ℓ)) i₀ = 0 := by
        rw [hf_fst]
        simp [Matrix.mulVec, dotProduct]
      rw [mulVec_linear_comb_eval A b e ψ hother d ℓ i₀, hf_snd, zero_mul, zero_add] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right (hΔ_ne ℓ)
    apply hf_ne
    rcases x₀ with k | ⟨⟩
    · exact hd0 k
    · exact ht0
  let d' : Fin (n + 1) → K := fun k ↦ (-t)⁻¹ * d k
  have hd'_sum : ∑ k : Fin (n + 1), d' k = 0 := by
    calc
      ∑ k : Fin (n + 1), d' k = (-t)⁻¹ * ∑ k : Fin (n + 1), d k := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hf_snd, mul_zero]
  have hd'_vec : ∑ k : Fin (n + 1), d' k • ψ k = ones := by
    have hsum_d : ∑ k : Fin (n + 1), d k • ψ k = -(t • ones) := eq_neg_of_add_eq_zero_left hf_fst
    calc
      ∑ k : Fin (n + 1), d' k • ψ k
          = ∑ k : Fin (n + 1), (-t)⁻¹ • (d k • ψ k) :=
            Finset.sum_congr rfl fun k _ ↦ mul_smul (-t)⁻¹ (d k) (ψ k)
      _ = (-t)⁻¹ • ∑ k : Fin (n + 1), d k • ψ k := Finset.smul_sum.symm
      _ = (-t)⁻¹ • -(t • ones) := by rw [hsum_d]
      _ = ((-t)⁻¹ * (-t)) • ones := by rw [← neg_smul, smul_smul]
      _ = ones := by rw [inv_mul_cancel₀ (neg_ne_zero.mpr ht_ne), one_smul]
  let S_A : K := (A.mulVec (fun _ : Fin r ↦ (1 : K))) i₀
  have hrel_d' : ∀ ℓ : Fin (n + 1), S_A = d' ℓ * Δ ℓ := fun ℓ ↦ by
    have h1 : (A.mulVec ((∑ k, d' k • ψ k) ∘ e ℓ)) i₀ = S_A := by
      rw [hd'_vec]; rfl
    rw [mulVec_linear_comb_eval A b e ψ hother d' ℓ i₀, hd'_sum, zero_mul, zero_add] at h1
    exact h1.symm
  have hd'_eq : ∀ ℓ : Fin (n + 1), d' ℓ = S_A * (Δ ℓ)⁻¹ := fun ℓ ↦ by
    calc
      d' ℓ = (d' ℓ * Δ ℓ) * (Δ ℓ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (hΔ_ne ℓ), mul_one]
      _ = S_A * (Δ ℓ)⁻¹ := by rw [← hrel_d' ℓ]
  have hSA0 : S_A = 0 := by
    have h0 : (0 : K) = S_A * ∑ ℓ : Fin (n + 1), (Δ ℓ)⁻¹ := by
      calc
        (0 : K) = ∑ ℓ : Fin (n + 1), d' ℓ := hd'_sum.symm
        _ = ∑ ℓ : Fin (n + 1), S_A * (Δ ℓ)⁻¹ := Finset.sum_congr rfl fun ℓ _ ↦ hd'_eq ℓ
        _ = S_A * ∑ ℓ : Fin (n + 1), (Δ ℓ)⁻¹ := (Finset.mul_sum _ _ _).symm
    exact (mul_eq_zero.mp h0.symm).resolve_right hsum_inv_ne
  have hd'_zero : ∀ ℓ : Fin (n + 1), d' ℓ = 0 := fun ℓ ↦ by rw [hd'_eq ℓ, hSA0, zero_mul]
  have hones0 : ones = 0 := by
    rw [← hd'_vec]
    exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [hd'_zero ℓ, zero_smul]
  have h10 : (1 : K) = 0 := congr_fun hones0 ⟨0, hn⟩
  exact one_ne_zero h10

/-- Over any field `K` and for positive arity `1 ≤ r`, an affine subspace predicate satisfies
`nrd (affineSubspacePred A b) n ≤ n` for all `n`. -/
theorem nrd_affineSubspacePred_le_of_arity_pos {K : Type*} [Field K] {m r : ℕ}
    (hr : 1 ≤ r) (A : Matrix (Fin m) (Fin r) K) (b : Fin m → K) (n : ℕ) :
    nrd (affineSubspacePred A b) n ≤ n := by
  by_cases hn : 1 ≤ n
  · exact nrd_affineSubspacePred_le_of_pos A b hn
  · have hn0 : n = 0 := by omega
    subst hn0
    apply nrd_le_of_forall
    intro H _
    have hempty : H.edges = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e _ ↦ Fin.elim0 (e ⟨0, hr⟩)
    simp [hempty]

/-- Over any field `K`, a homogeneous linear subspace predicate `b = 0` satisfies
`nrd (affineSubspacePred A 0) n ≤ n`. -/
theorem nrd_linearSubspacePred_le {K : Type*} [Field K] {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) K) (n : ℕ) :
    nrd (affineSubspacePred A 0) n ≤ n := by
  classical
  apply nrd_le_of_forall
  intro H hH
  obtain ⟨ψ, row, hother, hself⟩ := exists_row_witness hH
  let w : H.edges.attach → (Fin n → K) := fun e u ↦
    ∑ j : Fin r, if e.1.1 j = u then A (row e.1) j else 0
  simpa using card_le_of_functional_pairing H.edges.attach w fun e₀ ↦
    ⟨ψ e₀.1,
      fun e hne ↦ by
        rw [mulVec_comp_eq_sum, congr_fun (hother e₀.1 e.1 (fun h ↦ hne (Subtype.ext h))) (row e.1),
          Pi.zero_apply],
      by rw [mulVec_comp_eq_sum]; exact hself e₀.1⟩

/-- The Boolean 1-in-3 SAT predicate `{(0, 0, 1), (0, 1, 0), (1, 0, 0)} ⊆ {0, 1}^3`. -/
@[expose] def oneInThreePred : Set (Fin 3 → Fin 2) := {![0, 0, 1], ![0, 1, 0], ![1, 0, 0]}

/-- Definitional unfolding of `oneInThreePred`. -/
theorem oneInThreePred_def :
    oneInThreePred = ({![0, 0, 1], ![0, 1, 0], ![1, 0, 0]} : Set (Fin 3 → Fin 2)) := rfl

/-- Membership characterization for `oneInThreePred`. -/
@[simp]
theorem mem_oneInThreePred_iff {x : Fin 3 → Fin 2} :
    x ∈ oneInThreePred ↔ x = ![0, 0, 1] ∨ x = ![0, 1, 0] ∨ x = ![1, 0, 0] := by
  simp [oneInThreePred_def]

/-- Embedding `oneInThreePred` into `x + y + z = 1` yields `nrd oneInThreePred n ≤ n`. -/
theorem nrd_oneInThreePred_le (n : ℕ) : nrd oneInThreePred n ≤ n := by
  let A : Matrix (Fin 1) (Fin 3) ℚ := fun _ _ ↦ 1
  let b : Fin 1 → ℚ := fun _ ↦ 1
  let emb : Fin 2 → ℚ := fun a ↦ (a.val : ℚ)
  have hx3 : ∀ x : Fin 3 → Fin 2, x = ![x 0, x 1, x 2] := fun x ↦
    funext fun i ↦ by fin_cases i <;> rfl
  have hcheck : ∀ a b c : Fin 2,
      ((a.val : ℚ) + (b.val : ℚ) + (c.val : ℚ) = 1 ↔
        (![a, b, c] : Fin 3 → Fin 2) = ![0, 0, 1] ∨
        (![a, b, c] : Fin 3 → Fin 2) = ![0, 1, 0] ∨
        (![a, b, c] : Fin 3 → Fin 2) = ![1, 0, 0]) := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num
  have hemb : ∀ x : Fin 3 → Fin 2, emb ∘ x ∈ affineSubspacePred A b ↔ x ∈ oneInThreePred := by
    intro x
    have hmul : A.mulVec (emb ∘ x) = b ↔
        ((x 0).val : ℚ) + ((x 1).val : ℚ) + ((x 2).val : ℚ) = 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ funext fun _ ↦ ?_⟩
      · simpa [A, b, emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using
          congr_fun h 0
      · simpa [A, b, emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using h
    rw [mem_affineSubspacePred_iff, hmul, mem_oneInThreePred_iff]
    conv_rhs => rw [hx3 x]
    exact hcheck (x 0) (x 1) (x 2)
  exact (nrd_le_of_preimage emb hemb n).trans
    (nrd_affineSubspacePred_le_of_arity_pos (by decide : 1 ≤ 3) A b n)

/-- A Boolean predicate `P ⊆ {0, 1}^r` is balanced if it is closed under odd-length alternating
sums `t_0 - t_1 + ... + t_{2k}` that remain in `{0, 1}^r`. -/
@[expose] def IsBalancedBoolean {r : ℕ} (P : Set (Fin r → Fin 2)) : Prop :=
  ∀ (k : ℕ) (t : Fin (2 * k + 1) → Fin r → Fin 2),
    (∀ i, t i ∈ P) →
    ∀ s : Fin r → Fin 2,
      (∀ j, ((s j).val : ℤ) = ∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * ((t i j).val : ℤ)) →
      s ∈ P

/-- Definitional unfolding of `IsBalancedBoolean`. -/
theorem isBalancedBoolean_def {r : ℕ} (P : Set (Fin r → Fin 2)) :
    IsBalancedBoolean P ↔
      ∀ (k : ℕ) (t : Fin (2 * k + 1) → Fin r → Fin 2),
        (∀ i, t i ∈ P) →
        ∀ s : Fin r → Fin 2,
          (∀ j, ((s j).val : ℤ) = ∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * ((t i j).val : ℤ)) →
          s ∈ P := Iff.rfl

private lemma sum_neg_one_pow_odd (k : ℕ) : (∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have heven : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, hodd]; norm_num
    linarith

/-- The 1-in-3 SAT predicate is balanced. -/
theorem isBalancedBoolean_oneInThreePred : IsBalancedBoolean oneInThreePred := by
  intro k t ht s hs
  have hrow_sum : ∀ x : Fin 3 → Fin 2,
      (x = ![0, 0, 1] ∨ x = ![0, 1, 0] ∨ x = ![1, 0, 0]) →
      ∑ j : Fin 3, ((x j).val : ℤ) = 1 := by decide
  have hchar : ∀ x : Fin 3 → Fin 2,
      (∑ j : Fin 3, ((x j).val : ℤ) = 1) →
      (x = ![0, 0, 1] ∨ x = ![0, 1, 0] ∨ x = ![1, 0, 0]) := by decide
  have hsum_all : ∑ j : Fin 3, ((s j).val : ℤ) = 1 := by
    calc
      ∑ j : Fin 3, ((s j).val : ℤ)
          = ∑ j : Fin 3, ∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * ((t i j).val : ℤ) :=
            Finset.sum_congr rfl fun j _ ↦ hs j
      _ = ∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * (∑ j : Fin 3, ((t i j).val : ℤ)) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [hrow_sum (t i) (mem_oneInThreePred_iff.mp (ht i)), mul_one]
      _ = 1 := sum_neg_one_pow_odd k
  exact mem_oneInThreePred_iff.mpr (hchar s hsum_all)

/-- The `k`-ary Boolean OR predicate `{0, 1}^k \ {0^k}`. -/
@[expose] def orPred (k : ℕ) : Set (Fin k → Fin 2) := {x | x ≠ 0}

/-- Definitional unfolding of `orPred`. -/
theorem orPred_def (k : ℕ) : orPred k = {x : Fin k → Fin 2 | x ≠ 0} := rfl

/-- Membership characterization for `orPred`. -/
@[simp]
theorem mem_orPred_iff {k : ℕ} {x : Fin k → Fin 2} : x ∈ orPred k ↔ x ≠ 0 := Iff.rfl

/-- The binary OR predicate `orPred 2` is not balanced, since
`(0, 1) - (1, 1) + (1, 0) = (0, 0)`. -/
theorem not_isBalancedBoolean_orPred_two : ¬ IsBalancedBoolean (orPred 2) := by
  intro hbal
  let t : Fin 3 → Fin 2 → Fin 2 := ![ ![0, 1], ![1, 1], ![1, 0] ]
  let s : Fin 2 → Fin 2 := ![0, 0]
  have ht_dec : ∀ i : Fin 3, t i ≠ 0 := by decide
  have hs : ∀ j : Fin 2,
      ((s j).val : ℤ) = ∑ i : Fin (2 * 1 + 1), (-1 : ℤ) ^ i.val * ((t i j).val : ℤ) := by
    decide
  have hnot : s = 0 := by decide
  exact mem_orPred_iff.mp (hbal 1 t (fun i ↦ mem_orPred_iff.mpr (ht_dec i)) s hs) hnot

private lemma exists_mem_sdiff_of_card_eq_ne {α : Type*}
    {S S' : Finset α} (hcard : S'.card = S.card) (hne : S' ≠ S) :
    ∃ v ∈ S', v ∉ S :=
  Finset.not_subset.mp fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)

/-- The complete `k`-uniform hypergraph on `n` vertices shows
`Nat.choose n k ≤ nrd (orPred k) n`. -/
theorem choose_le_nrd_orPred (k n : ℕ) :
    Nat.choose n k ≤ nrd (orPred k) n := by
  classical
  let subsets : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
  let edgeOf : subsets → Fin k → Fin n := fun S ↦
    S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  have hedge_inj : Function.Injective edgeOf := fun S₁ S₂ h ↦ Subtype.ext <| by
    have hrange : ∀ S : subsets, Finset.univ.image (edgeOf S) = S.1 := fun S ↦ by
      ext v; simp [edgeOf]
    rw [← hrange S₁, ← hrange S₂, h]
  let H : UniformHypergraph (Fin k) (Fin n) := { edges := Finset.univ.image edgeOf }
  have hcard : H.edges.card = Nat.choose n k := by
    rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hnr : IsNonRedundant (orPred k) H := by
    rw [isNonRedundant_iff]
    intro e he
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp he
    let ψ : Fin n → Fin 2 := fun v ↦ if v ∈ S.1 then 0 else 1
    refine ⟨ψ, fun e' he' hne ↦ ?_, fun hmem ↦ hmem <| funext fun j ↦ ?_⟩
    · obtain ⟨S', -, rfl⟩ := Finset.mem_image.mp he'
      have hcard_eq : S'.1.card = S.1.card :=
        (Finset.mem_powersetCard.mp S'.2).2.trans (Finset.mem_powersetCard.mp S.2).2.symm
      obtain ⟨v, hvS', hvS⟩ :=
        exists_mem_sdiff_of_card_eq_ne hcard_eq (fun heq ↦ hne (congrArg edgeOf (Subtype.ext heq)))
      obtain ⟨j, -, hjv⟩ := Finset.mem_image.mp
        (by simpa [edgeOf] using hvS' : v ∈ Finset.univ.image (edgeOf S'))
      intro hzero
      have hval := congr_fun hzero j
      simp [ψ, hvS, hjv] at hval
    · have hj : edgeOf S j ∈ S.1 := Finset.orderEmbOfFin_mem S.1 _ j
      simp [ψ, hj]
  exact hcard ▸ le_nrd_of_fin hnr

/-- For binary OR, `Nat.choose n 2 ≤ nrd (orPred 2) n`. -/
theorem choose_two_le_nrd_orPred_two (n : ℕ) :
    Nat.choose n 2 ≤ nrd (orPred 2) n :=
  choose_le_nrd_orPred 2 n

/-! ### Section 1 and Section 2 Concrete Substructure Examples -/

/-- The 4-ary Boolean predicate `{(0,0,0,0), (0,0,0,1), (0,1,1,0), (1,1,1,1)}`. -/
@[expose] def eqAPred : Set (Fin 4 → Fin 2) :=
  {![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 1, 0], ![1, 1, 1, 1]}

/-- Definitional unfolding of `eqAPred`. -/
theorem eqAPred_def :
    eqAPred =
      ({![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 1, 0], ![1, 1, 1, 1]} : Set (Fin 4 → Fin 2)) := rfl

/-- Membership characterization for `eqAPred`. -/
@[simp]
theorem mem_eqAPred_iff {x : Fin 4 → Fin 2} :
    x ∈ eqAPred ↔
      x = ![0, 0, 0, 0] ∨ x = ![0, 0, 0, 1] ∨ x = ![0, 1, 1, 0] ∨ x = ![1, 1, 1, 1] := by
  simp [eqAPred_def]

/-- `(x₁, x₂) ∈ OR₂ ↔ (0, 1 - x₁, 1 - x₁, 1 - x₂) ∈ eqAPred` exhibits `orPred 2` as an
`(∅, {0}, {0}, {1})`-substructure of `eqAPred`. -/
theorem isSubstructure_eqA :
    IsSubstructure (orPred 2) Set.univ eqAPred Set.univ ![∅, {0}, {0}, {1}] := by
  let I : Fin 4 → Finset (Fin 2) := ![∅, {0}, {0}, {1}]
  let g : (j : Fin 4) → (I j → Fin 2) → Fin 2
    | ⟨0, _⟩ => fun _ ↦ 0
    | ⟨1, _⟩ => fun u ↦ 1 - u ⟨0, by simp [I]⟩
    | ⟨2, _⟩ => fun u ↦ 1 - u ⟨0, by simp [I]⟩
    | ⟨3, _⟩ => fun u ↦ 1 - u ⟨1, by simp [I]⟩
  have hvec : ∀ x : Fin 2 → Fin 2,
      (fun j ↦ g j (projTuple (I j) x)) = ![0, 1 - x 0, 1 - x 0, 1 - x 1] := fun x ↦ by
    funext j; fin_cases j <;> rfl
  have hiff : ∀ x : Fin 2 → Fin 2,
      ((![0, 1 - x 0, 1 - x 0, 1 - x 1] : Fin 4 → Fin 2) = ![0, 0, 0, 0] ∨
       (![0, 1 - x 0, 1 - x 0, 1 - x 1] : Fin 4 → Fin 2) = ![0, 0, 0, 1] ∨
       (![0, 1 - x 0, 1 - x 0, 1 - x 1] : Fin 4 → Fin 2) = ![0, 1, 1, 0] ∨
       (![0, 1 - x 0, 1 - x 0, 1 - x 1] : Fin 4 → Fin 2) = ![1, 1, 1, 1]) ↔ x ≠ 0 := by decide
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hvec x]; exact mem_eqAPred_iff.mpr ((hiff x).mpr (mem_orPred_iff.mp hx))
  · rw [hvec x]
    exact ⟨Set.mem_univ _,
      fun hmem ↦ hx.2 (mem_orPred_iff.mpr ((hiff x).mp (mem_eqAPred_iff.mp hmem)))⟩

/-- Quadratic lower bound `Nat.choose (n - 1) 2 ≤ nrd eqAPred n` via the gadget `(0, u, u, v)`. -/
theorem nrd_eqAPred_lower_bound (n : ℕ) :
    Nat.choose (n - 1) 2 ≤ nrd eqAPred n := by
  have hnot_eqA : (![0, 1, 1, 1] : Fin 4 → Fin 2) ∉ eqAPred := by
    rw [mem_eqAPred_iff]; decide
  classical
  by_cases hn : n = 0
  · subst hn; simp
  let v₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let pairs : Finset (Finset (Fin n)) := Finset.powersetCard 2 (Finset.univ.erase v₀)
  let edgeOf : pairs → Fin 4 → Fin n := fun S ↦
    let emb := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
    ![v₀, emb ⟨0, by omega⟩, emb ⟨0, by omega⟩, emb ⟨1, by omega⟩]
  have hedge_inj : Function.Injective edgeOf := fun S₁ S₂ h ↦ Subtype.ext <| by_contra fun hne ↦ by
    have hcard_eq : S₁.1.card = S₂.1.card :=
      (Finset.mem_powersetCard.mp S₁.2).2.trans (Finset.mem_powersetCard.mp S₂.2).2.symm
    obtain ⟨w, hw₁, hw₂⟩ := exists_mem_sdiff_of_card_eq_ne hcard_eq hne
    let emb₁ := S₁.1.orderEmbOfFin (Finset.mem_powersetCard.mp S₁.2).2
    let emb₂ := S₂.1.orderEmbOfFin (Finset.mem_powersetCard.mp S₂.2).2
    obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp
      (by simpa [emb₁] using hw₁ : w ∈ Finset.univ.image emb₁)
    have h1 : emb₁ ⟨0, by omega⟩ = emb₂ ⟨0, by omega⟩ := congr_fun h 1
    have h3 : emb₁ ⟨1, by omega⟩ = emb₂ ⟨1, by omega⟩ := congr_fun h 3
    fin_cases idx
    · exact hw₂ (h1 ▸ Finset.orderEmbOfFin_mem S₂.1 _ _)
    · exact hw₂ (h3 ▸ Finset.orderEmbOfFin_mem S₂.1 _ _)
  let H : UniformHypergraph (Fin 4) (Fin n) := { edges := Finset.univ.image edgeOf }
  have hcard : H.edges.card = Nat.choose (n - 1) 2 := by
    rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, Fintype.card_fin]
  have hnr : IsNonRedundant eqAPred H := by
    rw [isNonRedundant_iff]
    intro e he
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp he
    let ψ : Fin n → Fin 2 := fun w ↦ if w ∈ S.1 then 1 else 0
    have hv₀_not : v₀ ∉ S.1 :=
      fun hv ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp S.2).1 hv)).1 rfl
    refine ⟨ψ, fun e' he' hne ↦ ?_, ?_⟩
    · obtain ⟨S', -, rfl⟩ := Finset.mem_image.mp he'
      have hcard_eq : S'.1.card = S.1.card :=
        (Finset.mem_powersetCard.mp S'.2).2.trans (Finset.mem_powersetCard.mp S.2).2.symm
      obtain ⟨w₀, hw₀S', hw₀S⟩ :=
        exists_mem_sdiff_of_card_eq_ne hcard_eq (fun heq ↦ hne (congrArg edgeOf (Subtype.ext heq)))
      let emb' := S'.1.orderEmbOfFin (Finset.mem_powersetCard.mp S'.2).2
      let u := emb' ⟨0, by omega⟩
      let v := emb' ⟨1, by omega⟩
      have hnot_both : ¬ (u ∈ S.1 ∧ v ∈ S.1) := by
        rintro ⟨huS, hvS⟩
        obtain ⟨idx, -, rfl⟩ :=
          Finset.mem_image.mp (by simpa [emb'] using hw₀S' : w₀ ∈ Finset.univ.image emb')
        fin_cases idx
        · exact hw₀S huS
        · exact hw₀S hvS
      have hcomp : ψ ∘ edgeOf S' = ![0, ψ u, ψ u, ψ v] := by
        funext j; fin_cases j
        · simp [edgeOf, ψ, hv₀_not]
        · rfl
        · rfl
        · rfl
      rw [hcomp, mem_eqAPred_iff]
      by_cases huS : u ∈ S.1 <;> by_cases hvS : v ∈ S.1
      · exact absurd ⟨huS, hvS⟩ hnot_both
      all_goals simp [ψ, huS, hvS]
    · have hcomp : ψ ∘ edgeOf S = ![0, 1, 1, 1] := by
        funext j; fin_cases j <;> simp [edgeOf, ψ, hv₀_not]
      rwa [hcomp]
  exact hcard ▸ le_nrd_of_fin hnr

/-- The punctured ternary linear predicate
`{(x, y, z) ∈ (ZMod 3)^3 \ {(0,0,0)} | x + y + z = 0}`. -/
@[expose] def threeLinStarPred : Set (Fin 3 → ZMod 3) := {x | x ≠ 0 ∧ x 0 + x 1 + x 2 = 0}

/-- Definitional unfolding of `threeLinStarPred`. -/
theorem threeLinStarPred_def :
    threeLinStarPred = {x : Fin 3 → ZMod 3 | x ≠ 0 ∧ x 0 + x 1 + x 2 = 0} := rfl

/-- Membership characterization for `threeLinStarPred`. -/
@[simp]
theorem mem_threeLinStarPred_iff {x : Fin 3 → ZMod 3} :
    x ∈ threeLinStarPred ↔ x ≠ 0 ∧ x 0 + x 1 + x 2 = 0 := Iff.rfl

/-- The full ternary linear predicate `{(x, y, z) ∈ (ZMod 3)^3 | x + y + z = 0}`. -/
@[expose] def threeLinStarSupPred : Set (Fin 3 → ZMod 3) := {x | x 0 + x 1 + x 2 = 0}

/-- Definitional unfolding of `threeLinStarSupPred`. -/
theorem threeLinStarSupPred_def :
    threeLinStarSupPred = {x : Fin 3 → ZMod 3 | x 0 + x 1 + x 2 = 0} := rfl

/-- Membership characterization for `threeLinStarSupPred`. -/
@[simp]
theorem mem_threeLinStarSupPred_iff {x : Fin 3 → ZMod 3} :
    x ∈ threeLinStarSupPred ↔ x 0 + x 1 + x 2 = 0 := Iff.rfl

/-- `threeLinStarPred` is a subset of `threeLinStarSupPred`. -/
theorem threeLinStarPred_subset_sup : threeLinStarPred ⊆ threeLinStarSupPred := fun _ hx ↦ hx.2

private def threeLinG1 (a b : Fin 2) : ZMod 3 :=
  match a.val, b.val with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | _, _ => 0

private def threeLinG2 (a b : Fin 2) : ZMod 3 :=
  match a.val, b.val with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 2

private def threeLinG3 (a b : Fin 2) : ZMod 3 :=
  match a.val, b.val with | 0, 0 => 0 | 0, 1 => 2 | 1, 0 => 2 | _, _ => 1

/-- `orPred 3 | Set.univ` is a `({0, 1}, {0, 2}, {1, 2})`-substructure of
`threeLinStarPred | threeLinStarSupPred`. -/
theorem isSubstructure_threeLinStar :
    IsSubstructure (orPred 3) Set.univ threeLinStarPred threeLinStarSupPred
      ![{0, 1}, {0, 2}, {1, 2}] := by
  let I : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]
  let g : (j : Fin 3) → (I j → Fin 2) → ZMod 3
    | ⟨0, _⟩ => fun u ↦ threeLinG1 (u ⟨0, by simp [I]⟩) (u ⟨1, by simp [I]⟩)
    | ⟨1, _⟩ => fun u ↦ threeLinG2 (u ⟨0, by simp [I]⟩) (u ⟨2, by simp [I]⟩)
    | ⟨2, _⟩ => fun u ↦ threeLinG3 (u ⟨1, by simp [I]⟩) (u ⟨2, by simp [I]⟩)
  have hvec : ∀ x : Fin 3 → Fin 2,
      (fun j ↦ g j (projTuple (I j) x)) =
        ![threeLinG1 (x 0) (x 1), threeLinG2 (x 0) (x 2), threeLinG3 (x 1) (x 2)] := fun x ↦ by
    funext j; fin_cases j <;> rfl
  have hiff : ∀ x : Fin 3 → Fin 2,
      let y : Fin 3 → ZMod 3 :=
        ![threeLinG1 (x 0) (x 1), threeLinG2 (x 0) (x 2), threeLinG3 (x 1) (x 2)]
      y 0 + y 1 + y 2 = 0 ∧ (y ≠ 0 ↔ x ≠ 0) := by decide
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hvec x]
    exact mem_threeLinStarPred_iff.mpr ⟨(hiff x).2.mpr (mem_orPred_iff.mp hx), (hiff x).1⟩
  · rw [hvec x]
    exact ⟨mem_threeLinStarSupPred_iff.mpr (hiff x).1,
      fun hmem ↦ hx.2 (mem_orPred_iff.mpr ((hiff x).2.mp (mem_threeLinStarPred_iff.mp hmem).1))⟩

/-- `orPred 3 | Set.univ` is a `({0, 1}, {0, 2}, {1, 2})`-substructure of
`threeLinStarPred | Set.univ`. -/
theorem isSubstructure_threeLinStar_univ :
    IsSubstructure (orPred 3) Set.univ threeLinStarPred Set.univ
      ![{0, 1}, {0, 2}, {1, 2}] :=
  let ⟨g, hP, hQP⟩ := isSubstructure_threeLinStar
  ⟨g, hP, fun x hx ↦ ⟨Set.mem_univ _, (hQP x hx).2⟩⟩

end Papers.arxiv_2605_19055
