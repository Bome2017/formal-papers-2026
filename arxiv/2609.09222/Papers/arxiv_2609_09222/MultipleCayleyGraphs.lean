module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.AlgebraHelpers
public import Papers.arxiv_2609_09222.Invariants

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiple Cayley Graphs on the Same Group

This module formalizes Section 21 of `arXiv:2609.09222` (Proposition 21.1 /
`\label{prop:same-type}`, Example 21.2, Theorem 21.3 / `\label{thm:max}`, and Remark 21.4):

1. Proves `spectralAlgebra_algEquiv_iff_exists_orbitPartition_equiv` (sharp repair of Proposition
   21.1): when $\mathrm{char}(K) \nmid |G|$, $\mathcal{A}_K(\mathrm{Cay}(G, S)) \simeq_a[K]
   \mathcal{A}_K(\mathrm{Cay}(G, S'))$ iff there exists a bijection of Galois-orbit partitions
   matching the $K$-isomorphism types of the Wedderburn field factors.
2. Proves `erratum_prop_same_type_orbit_sizes_false`: refutes the literal orbit-sizes criterion of
   Proposition 21.1 (`Spec_Clay.tex:1693–1700`) over $\mathbb{Q}$ on
   $\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/13\mathbb{Z}$ via connection sets with Galois-orbit
   size multiset $\{1, 1, 2\}$ whose quadratic factors are $\mathbb{Q}(\sqrt{5}) \not\simeq
   \mathbb{Q}(\sqrt{13})$.
3. Proves `example_ZMod12_non_isomorphic`: distinguishes $S_1 = \{1, -1\}$ ($\dim = 7$, $6$ orbits)
   and $S_2 = \{3, -3\}$ ($\dim = 3$, $3$ orbits) on $\mathbb{Z}/12\mathbb{Z}$.
4. Proves `finrank_spectralAlgebra_zmod_le_and_eq_cycle`:
   $\dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(\mathbb{Z}/N\mathbb{Z}, S)) \le
   \lfloor N/2 \rfloor + 1$ for $N \ge 3$, achieved by $S = \{1, -1\}$.
5. Proves `card_inversion_orbits_zmod2_prod_zmod4`: on $\mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/4\mathbb{Z}$, inversion on $\widehat{G}$ has $6 > \lfloor 8/2 \rfloor + 1 = 5$
   orbits.

## Main declarations

- `Papers.«arxiv-2609.09222».spectralAlgebra_algEquiv_iff_exists_orbitPartition_equiv`
- `Papers.«arxiv-2609.09222».erratum_prop_same_type_orbit_sizes_false`
- `Papers.«arxiv-2609.09222».example_ZMod12_non_isomorphic`
- `Papers.«arxiv-2609.09222».finrank_spectralAlgebra_zmod_le_and_eq_cycle`
- `Papers.«arxiv-2609.09222».card_inversion_orbits_zmod2_prod_zmod4`

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Section 21).

## Source notes

- **Proposition 21.1** (`\label{prop:same-type}`, `Spec_Clay.tex:1693–1700`): literally states
  $\mathcal{A}_K(\mathrm{Cay}(G, S)) \cong \mathcal{A}_K(\mathrm{Cay}(G, S'))$ iff the
  eigenvalues have the same partition into Galois orbits of the same sizes, omitting both
  $\mathrm{char}(K) \nmid |G|$ and the requirement that matched orbits yield $K$-isomorphic field
  extensions. `erratum_prop_same_type_orbit_sizes_false` proves the counterexample on
  $\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/13\mathbb{Z}$ over $\mathbb{Q}$, while
  `spectralAlgebra_algEquiv_iff_exists_orbitPartition_equiv` proves the sharp equivalence.
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

section MultipleCayleyGraphs

/-- Proposition 21.1 (`\label{prop:same-type}`): when $\mathrm{char}(K) \nmid |G|$, two Cayley
graphs on $G$ have $K$-isomorphic spectral algebras if and only if there is a bijection between
their Galois-orbit partitions matching the $K$-isomorphism types of the Wedderburn field
factors. (Sharp repair of the literal statement in `Spec_Clay.tex:1693–1700`, which omits
$\mathrm{char}(K) \nmid |G|$ and assumes orbit sizes alone suffice; see
`erratum_prop_same_type_orbit_sizes_false`.) -/
theorem spectralAlgebra_algEquiv_iff_exists_orbitPartition_equiv (K : Type*) [Field K]
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S S' : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (hS' : IsSymmetricConnectionSet (S' : Set G))
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    Nonempty (spectralAlgebra K (addCayley (S : Set G)) ≃ₐ[K]
      spectralAlgebra K (addCayley (S' : Set G))) ↔
    ∃ e : orbitPartition K G S ≃ orbitPartition K G S',
      ∀ 𝒪 : orbitPartition K G S,
        Nonempty ((K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) ≃ₐ[K]
          (K[X] ⧸ Ideal.span {orbitMinpoly K G S' (e 𝒪).1})) := by
  constructor
  · rintro ⟨Φ⟩
    let Ψ := (spectralAlgebraEquivPiOrbitQuotient K hS hchar).symm.trans
      (Φ.trans (spectralAlgebraEquivPiOrbitQuotient K hS' hchar))
    obtain ⟨e, he⟩ := piFieldEquivFactors Ψ
    exact ⟨e, fun 𝒪 ↦ ⟨he 𝒪⟩⟩
  · rintro ⟨e, he⟩
    let φ := fun 𝒪 ↦ Classical.choice (he 𝒪)
    let Ψ : (∀ 𝒪 : orbitPartition K G S, K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) ≃ₐ[K]
        (∀ 𝒪' : orbitPartition K G S', K[X] ⧸ Ideal.span {orbitMinpoly K G S' 𝒪'.1}) :=
      { toFun := fun x 𝒪' ↦ by
          have heq : orbitMinpoly K G S' (e (e.symm 𝒪')).1 = orbitMinpoly K G S' 𝒪'.1 := by
            rw [e.apply_symm_apply]
          exact Ideal.quotientEquivAlgOfEq K (by rw [heq]) (φ (e.symm 𝒪') (x (e.symm 𝒪')))
        invFun := fun y 𝒪 ↦ (φ 𝒪).symm (y (e 𝒪))
        left_inv := fun x ↦ funext fun 𝒪 ↦ by
          have heq' : e.symm (e 𝒪) = 𝒪 := e.symm_apply_apply 𝒪
          have h1 : ∀ (𝒪₁ : orbitPartition K G S) (_h𝒪 : 𝒪₁ = 𝒪)
              (hp : Ideal.span {orbitMinpoly K G S' (e 𝒪₁).1} =
                Ideal.span {orbitMinpoly K G S' (e 𝒪).1}),
              Ideal.quotientEquivAlgOfEq K hp (φ 𝒪₁ (x 𝒪₁)) = φ 𝒪 (x 𝒪) := by
            intro 𝒪₁ _h𝒪 hp
            subst 𝒪₁
            obtain ⟨p, hp_eq⟩ := Ideal.Quotient.mk_surjective (φ 𝒪 (x 𝒪))
            rw [← hp_eq]
            exact Ideal.quotientEquivAlgOfEq_mk K hp p
          change (φ 𝒪).symm (Ideal.quotientEquivAlgOfEq K _
            (φ (e.symm (e 𝒪)) (x (e.symm (e 𝒪))))) = x 𝒪
          rw [h1 (e.symm (e 𝒪)) heq' _, AlgEquiv.symm_apply_apply]
        right_inv := fun y ↦ funext fun 𝒪' ↦ by
          have heq' : e (e.symm 𝒪') = 𝒪' := e.apply_symm_apply 𝒪'
          have h1 : ∀ (𝒪₂ : orbitPartition K G S') (_h𝒪 : 𝒪₂ = 𝒪')
              (hp : Ideal.span {orbitMinpoly K G S' 𝒪₂.1} =
                Ideal.span {orbitMinpoly K G S' 𝒪'.1}),
              Ideal.quotientEquivAlgOfEq K hp (y 𝒪₂) = y 𝒪' := by
            intro 𝒪₂ _h𝒪 hp
            subst 𝒪₂
            obtain ⟨p, hp_eq⟩ := Ideal.Quotient.mk_surjective (y 𝒪')
            rw [← hp_eq]
            exact Ideal.quotientEquivAlgOfEq_mk K hp p
          change Ideal.quotientEquivAlgOfEq K _
            (φ (e.symm 𝒪') ((φ (e.symm 𝒪')).symm (y (e (e.symm 𝒪'))))) = y 𝒪'
          rw [AlgEquiv.apply_symm_apply]
          exact h1 (e (e.symm 𝒪')) heq' _
        map_mul' := fun _ _ ↦ funext fun _ ↦ by simp [map_mul]
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [map_add]
        commutes' := fun c ↦ funext fun 𝒪' ↦ by
          change Ideal.quotientEquivAlgOfEq K _
            (φ (e.symm 𝒪') (algebraMap K _ c)) = algebraMap K _ c
          rw [AlgEquiv.commutes, AlgEquiv.commutes] }
    exact ⟨(spectralAlgebraEquivPiOrbitQuotient K hS hchar).trans
      (Ψ.trans (spectralAlgebraEquivPiOrbitQuotient K hS' hchar).symm)⟩

private lemma rat_sq_ne_of_prime_dvd {p m : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ m)
    (hndvd : ¬ (p ^ 2 ∣ m)) (q : ℚ) : q ^ 2 ≠ (m : ℚ) := by
  intro hq
  have hnum : q.num ^ 2 = (m : ℤ) * (q.den : ℤ) ^ 2 := by
    have h1 := congrArg (fun x : ℚ ↦ x * (q.den : ℚ) ^ 2) hq
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [← Rat.num_div_den q] at h1
    field_simp at h1
    exact_mod_cast (by linarith : (q.num : ℚ) ^ 2 = (m : ℚ) * (q.den : ℚ) ^ 2)
  have hnat : q.num.natAbs ^ 2 = m * q.den ^ 2 := by
    have h := congrArg Int.natAbs hnum
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  obtain ⟨t, rfl⟩ := hdvd
  have hnt : ¬ p ∣ t := fun ht ↦ hndvd (by obtain ⟨u, rfl⟩ := ht; exact ⟨u, by ring⟩)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow ⟨t * q.den ^ 2, by rw [hnat]; ring⟩
  have hpk : p * k ^ 2 = t * q.den ^ 2 := by
    have hmul : p * (p * k ^ 2) = p * (t * q.den ^ 2) := by
      calc p * (p * k ^ 2) = (p * k) ^ 2 := by ring
        _ = q.num.natAbs ^ 2 := by rw [hk]
        _ = p * (t * q.den ^ 2) := by rw [hnat]; ring
    exact mul_left_cancel₀ hp.ne_zero hmul
  have hden_dvd : p ∣ q.den :=
    hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ⟨k ^ 2, hpk.symm⟩).resolve_left hnt)
  exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ hden_dvd)

private lemma irreducible_quad_of_disc {b c : ℚ}
    (hnsq : ∀ q : ℚ, q ^ 2 ≠ b ^ 2 - 4 * c) :
    (X ^ 2 + C b * X + C c : ℚ[X]).Monic ∧
      Irreducible (X ^ 2 + C b * X + C c : ℚ[X]) := by
  let p : ℚ[X] := X ^ 2 + C b * X + C c
  have hlt : (C b * X + C c : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (C b * X : ℚ[X]).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    have h2 : (C c : ℚ[X]).natDegree ≤ 1 := by rw [Polynomial.natDegree_C]; omega
    exact lt_of_le_of_lt ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) (by omega)
  have hdeg_lt : (C b * X + C c : ℚ[X]).degree < (X ^ 2 : ℚ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [Polynomial.natDegree_X_pow] at hlt
    exact WithBot.coe_lt_coe.mpr hlt
  have hmon : p.Monic := by
    dsimp [p]
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hno_root : ∀ r : ℚ, ¬ p.IsRoot r := by
    intro r hr
    apply hnsq (2 * r + b)
    simp only [p, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hr
    linear_combination 4 * hr
  refine ⟨hmon, ?_⟩
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at h0; exact absurd h0 (by decide), ?_⟩
  intro u v hp
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_mul] at hp; exact hmon.ne_zero hp
  have hv0 : v ≠ 0 := fun h ↦ by rw [h, mul_zero] at hp; exact hmon.ne_zero hp
  have hdeg_uv : u.natDegree + v.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← hp, hdeg]
  by_cases hu_deg : u.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
    exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦
      hu0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg, h0, map_zero]))
  · by_cases hv_deg : v.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦
        hv0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg, h0, map_zero]))
    · exfalso
      have hu1 : u.natDegree = 1 := by omega
      have hu_lin : u = C (u.coeff 1) * X + C (u.coeff 0) := by
        ext n; rcases n with _ | _ | n
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < n + 2)]
      have hu1_ne : u.coeff 1 ≠ 0 := by
        rw [← hu1]; exact Polynomial.leadingCoeff_ne_zero.mpr hu0
      have hr : p.IsRoot (-u.coeff 0 / u.coeff 1) := by
        have hev : ∀ r : ℚ, u.eval r = u.coeff 1 * r + u.coeff 0 := fun r ↦ by
          calc u.eval r = (C (u.coeff 1) * X + C (u.coeff 0)).eval r :=
                congrArg (fun f : ℚ[X] ↦ f.eval r) hu_lin
            _ = u.coeff 1 * r + u.coeff 0 := by
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X]
        have hzero : u.eval (-u.coeff 0 / u.coeff 1) = 0 := by
          rw [hev]; field_simp; ring
        rw [Polynomial.IsRoot]; dsimp [p]
        rw [hp, Polynomial.eval_mul, hzero, zero_mul]
      exact hno_root (-u.coeff 0 / u.coeff 1) hr

private lemma not_algEquiv_quad_13_169_5_75 :
    IsEmpty ((ℚ[X] ⧸ Ideal.span {(X ^ 2 + C 13 * X + C (-169) : ℚ[X])}) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(X ^ 2 + C 5 * X + C (-75) : ℚ[X])})) := by
  refine ⟨fun φ ↦ ?_⟩
  let p₁ : ℚ[X] := X ^ 2 + C 13 * X + C (-169)
  let p₂ : ℚ[X] := X ^ 2 + C 5 * X + C (-75)
  have hp₂_mon : p₂.Monic := (irreducible_quad_of_disc fun q h ↦ by
    apply rat_sq_ne_of_prime_dvd (by decide) (by decide : 13 ∣ 325)
      (by decide : ¬ (13 ^ 2 ∣ 325)) q
    rw [h]; norm_num).1
  have hp₂_deg : p₂.natDegree = 2 := by
    dsimp [p₂]; simp only [map_neg, map_ofNat]; compute_degree!
  have hp₂_ne1 : p₂ ≠ 1 := fun h ↦ by rw [h, Polynomial.natDegree_one] at hp₂_deg; omega
  let u : ℚ[X] ⧸ Ideal.span {p₁} := Ideal.Quotient.mk _ (2 * X + C 13)
  have hu2 : u ^ 2 = algebraMap ℚ _ 845 := by
    rw [← sub_eq_zero]
    change Ideal.Quotient.mk (Ideal.span {p₁}) ((2 * X + C 13) ^ 2 - C 845) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨4, by dsimp [p₁]; simp only [map_neg, map_ofNat]; ring⟩
  have hy2 : (φ u) ^ 2 = algebraMap ℚ _ 845 := by rw [← map_pow, hu2, φ.commutes]
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ u)
  let r := q %ₘ p₂
  have hr_eq : Ideal.Quotient.mk (Ideal.span {p₂}) r = φ u := by
    rw [← hq, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨-(q /ₘ p₂), ?_⟩
    have hdiv := Polynomial.modByMonic_add_div q p₂
    change q %ₘ p₂ - q = p₂ * -(q /ₘ p₂)
    linear_combination hdiv
  have hr_deg : r.natDegree < 2 := hp₂_deg ▸ Polynomial.natDegree_modByMonic_lt q hp₂_mon hp₂_ne1
  let a := r.coeff 0
  let b := r.coeff 1
  have hr_lin : r = C a + C b * X := by
    ext n; rcases n with _ | _ | n
    · simp [a]
    · simp [b]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n + 2)]
  have hdvd : p₂ ∣ C (b * (2 * a - 5 * b)) * X + C (a ^ 2 + 75 * b ^ 2 - 845) := by
    have hdvd0 : p₂ ∣ (C a + C b * X) ^ 2 - C 845 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
        ← hr_lin, hr_eq, hy2]
      exact sub_self _
    have hid : C (b * (2 * a - 5 * b)) * X + C (a ^ 2 + 75 * b ^ 2 - 845) =
        ((C a + C b * X) ^ 2 - C 845) - C (b ^ 2) * p₂ := by
      dsimp [p₂]; simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]; ring
    rw [hid]; exact dvd_sub hdvd0 (dvd_mul_left p₂ _)
  have hrem0 : C (b * (2 * a - 5 * b)) * X + C (a ^ 2 + 75 * b ^ 2 - 845) = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd ?_
    have hdeg1 : (C (b * (2 * a - 5 * b)) * X : ℚ[X]).natDegree < p₂.natDegree := by
      rw [hp₂_deg]
      exact lt_of_le_of_lt Polynomial.natDegree_mul_le
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)
    have hdeg2 : (C (a ^ 2 + 75 * b ^ 2 - 845) : ℚ[X]).natDegree < p₂.natDegree := by
      rw [hp₂_deg, Polynomial.natDegree_C]; omega
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hdeg1 hdeg2)
  have h0 : a ^ 2 + 75 * b ^ 2 - 845 = 0 := by
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 0) hrem0
    rwa [Polynomial.coeff_add, Polynomial.coeff_mul_X_zero, zero_add,
      Polynomial.coeff_C_zero] at hc
  have h1 : b * (2 * a - 5 * b) = 0 := by
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hrem0
    rwa [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, add_zero] at hc
  rcases mul_eq_zero.mp h1 with hb | h2a
  · rw [hb] at h0
    exact rat_sq_ne_of_prime_dvd (by decide) (by decide : 5 ∣ 845)
      (by decide : ¬ (5 ^ 2 ∣ 845)) a (by push_cast; linarith)
  · have h325 : 325 * b ^ 2 = 5 * 26 ^ 2 := by
      linear_combination 4 * h0 - (2 * a + 5 * b) * h2a
    have h65 : 65 * b ^ 2 = 26 ^ 2 := by linarith
    have hb0 : b ≠ 0 := fun hb ↦ by rw [hb] at h65; norm_num at h65
    exact rat_sq_ne_of_prime_dvd (by decide) (by decide : 5 ∣ 65)
      (by decide : ¬ (5 ^ 2 ∣ 65)) (26 / b) (by field_simp; push_cast; linarith)

private lemma orbitPartition_spec_of_quad {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (hS_ne : S.card ≠ 0) {b c : ℚ}
    (hp_mon : (X ^ 2 + C b * X + C c : ℚ[X]).Monic)
    (hp_irr : Irreducible (X ^ 2 + C b * X + C c : ℚ[X]))
    (hspec : ∀ χ : AddChar G (AlgebraicClosure ℚ),
      charSum S χ = 0 ∨ charSum S χ = (S.card : AlgebraicClosure ℚ) ∨
        Polynomial.aeval (charSum S χ) (X ^ 2 + C b * X + C c : ℚ[X]) = 0)
    (χ₀ χ₂ : AddChar G (AlgebraicClosure ℚ)) (hχ₀ : charSum S χ₀ = 0)
    (hχ₂ : Polynomial.aeval (charSum S χ₂) (X ^ 2 + C b * X + C c : ℚ[X]) = 0) :
    let p : ℚ[X] := X ^ 2 + C b * X + C c
    let 𝒪₂ := galoisOrbit ℚ (charSum S χ₂)
    (orbitPartition ℚ G S).val.map Finset.card = {1, 1, 2} ∧
    𝒪₂ ∈ orbitPartition ℚ G S ∧ orbitMinpoly ℚ G S 𝒪₂ = p ∧
    ∀ 𝒪 ∈ orbitPartition ℚ G S, 𝒪 = 𝒪₂ ∨ (orbitMinpoly ℚ G S 𝒪).natDegree = 1 := by
  classical
  intro p 𝒪₂
  let 𝒪₀ := galoisOrbit ℚ (0 : AlgebraicClosure ℚ)
  let 𝒪_d := galoisOrbit ℚ ((S.card : ℚ) : AlgebraicClosure ℚ)
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card G) := by
    rw [ringChar.eq_zero]; exact zero_dvd_iff.not.mpr Fintype.card_ne_zero
  have hm_mem : ∀ (χ : AddChar G (AlgebraicClosure ℚ)),
      galoisOrbit ℚ (charSum S χ) ∈ orbitPartition ℚ G S := fun χ ↦
    mem_orbitPartition_iff.mpr ⟨_, (mem_cayleyEigenvalues_iff ℚ G S _).mpr ⟨χ, rfl⟩, rfl⟩
  have h0_mem : 𝒪₀ ∈ orbitPartition ℚ G S := by
    dsimp [𝒪₀]; rw [← hχ₀]; exact hm_mem χ₀
  have hd_mem : 𝒪_d ∈ orbitPartition ℚ G S := by
    have hc : charSum S (0 : AddChar G (AlgebraicClosure ℚ)) =
        ((S.card : ℚ) : AlgebraicClosure ℚ) := by simp
    dsimp [𝒪_d]; rw [← hc]; exact hm_mem 0
  have h2_mem : 𝒪₂ ∈ orbitPartition ℚ G S := hm_mem χ₂
  have hpart : orbitPartition ℚ G S = {𝒪₀, 𝒪_d, 𝒪₂} := by
    ext 𝒪; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h𝒪 ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
    obtain ⟨x, hx, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
    obtain ⟨χ, rfl⟩ := (mem_cayleyEigenvalues_iff ℚ G S x).mp hx
    rcases hspec χ with h | h | h
    · left; rw [h]
    · right; left; rw [h]; rfl
    · right; right
      have hm_eq : minpoly ℚ (charSum S χ) = minpoly ℚ (charSum S χ₂) :=
        (minpoly.eq_of_irreducible_of_monic hp_irr h hp_mon).symm.trans
          (minpoly.eq_of_irreducible_of_monic hp_irr hχ₂ hp_mon)
      exact galoisOrbit_eq_of_mem ((mem_galoisOrbit_iff_minpoly_eq ℚ _ _).mpr hm_eq)
  have hm0 : orbitMinpoly ℚ G S 𝒪₀ = X := by
    rw [orbitMinpoly_eq_minpoly_of_mem h0_mem (self_mem_galoisOrbit ℚ _)]
    exact (minpoly.eq_of_irreducible_of_monic Polynomial.irreducible_X (by simp)
      Polynomial.monic_X).symm
  have hmd : orbitMinpoly ℚ G S 𝒪_d = X - C (S.card : ℚ) := by
    rw [orbitMinpoly_eq_minpoly_of_mem hd_mem (self_mem_galoisOrbit ℚ _)]
    exact (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C _) (by simp)
      (Polynomial.monic_X_sub_C _)).symm
  have hm2 : orbitMinpoly ℚ G S 𝒪₂ = p := by
    rw [orbitMinpoly_eq_minpoly_of_mem h2_mem (self_mem_galoisOrbit ℚ _)]
    exact (minpoly.eq_of_irreducible_of_monic hp_irr hχ₂ hp_mon).symm
  have hp_deg : p.natDegree = 2 := by
    have hlt : (C b * X + C c : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (C b * X : ℚ[X]).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
      have h2 : (C c : ℚ[X]).natDegree ≤ 1 := by rw [Polynomial.natDegree_C]; omega
      exact lt_of_le_of_lt ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) (by omega)
    rw [show p = X ^ 2 + (C b * X + C c) from add_assoc _ _ _,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have h0d : 𝒪₀ ≠ 𝒪_d := fun h ↦ by
    have heq : (X : ℚ[X]) = X - C (S.card : ℚ) := by
      calc (X : ℚ[X]) = orbitMinpoly ℚ G S 𝒪₀ := hm0.symm
        _ = orbitMinpoly ℚ G S 𝒪_d := by rw [h]
        _ = X - C (S.card : ℚ) := hmd
    have hev := congrArg (fun f : ℚ[X] ↦ f.eval 0) heq
    simp [Nat.cast_ne_zero.mpr hS_ne] at hev
  have h02 : 𝒪₀ ≠ 𝒪₂ := fun h ↦ by
    have heq : (X : ℚ[X]) = p := by
      calc (X : ℚ[X]) = orbitMinpoly ℚ G S 𝒪₀ := hm0.symm
        _ = orbitMinpoly ℚ G S 𝒪₂ := by rw [h]
        _ = p := hm2
    have hd := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_X, hp_deg] at hd
    omega
  have hd2 : 𝒪_d ≠ 𝒪₂ := fun h ↦ by
    have heq : (X - C (S.card : ℚ) : ℚ[X]) = p := by
      calc (X - C (S.card : ℚ) : ℚ[X]) = orbitMinpoly ℚ G S 𝒪_d := hmd.symm
        _ = orbitMinpoly ℚ G S 𝒪₂ := by rw [h]
        _ = p := hm2
    have hd := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_X_sub_C, hp_deg] at hd
    omega
  have hval : (orbitPartition ℚ G S).val = 𝒪₀ ::ₘ 𝒪_d ::ₘ {𝒪₂} := by
    rw [hpart, Finset.insert_val_of_notMem (by simp [h0d, h02]),
      Finset.insert_val_of_notMem (by simp [hd2]), Finset.singleton_val]
  refine ⟨?_, h2_mem, hm2, fun 𝒪 h𝒪 ↦ ?_⟩
  · rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
      ← natDegree_orbitMinpoly_eq_card hchar h0_mem, hm0,
      ← natDegree_orbitMinpoly_eq_card hchar hd_mem, hmd,
      ← natDegree_orbitMinpoly_eq_card hchar h2_mem, hm2, hp_deg,
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
    simp [Multiset.insert_eq_cons]
  · rw [hpart] at h𝒪; rcases Finset.mem_insert.mp h𝒪 with rfl | h𝒪
    · right; rw [hm0, Polynomial.natDegree_X]
    · rcases Finset.mem_insert.mp h𝒪 with rfl | h𝒪
      · right; rw [hmd, Polynomial.natDegree_X_sub_C]
      · left; exact Finset.mem_singleton.mp h𝒪

private lemma sum_zmod_addChar_eq_zero {N : ℕ} [NeZero N]
    (χ : AddChar (ZMod N) (AlgebraicClosure ℚ)) (hχ : χ 1 ≠ 1) :
    ∑ y : ZMod N, χ y = 0 := by
  have hshift : χ 1 * ∑ y : ZMod N, χ y = ∑ y : ZMod N, χ y := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.addLeft (1 : ZMod N)) (fun _ ↦ by simp) fun y _ ↦ ?_
    simp [AddChar.map_add_eq_mul]
  exact (mul_eq_zero.mp (by linear_combination hshift : (χ 1 - 1) * _ = 0)).resolve_left
    (sub_ne_zero.mpr hχ)

private lemma charSum_S1_spec (χ : AddChar (ZMod 5 × ZMod 13) (AlgebraicClosure ℚ)) :
    let S₁ : Finset (ZMod 5 × ZMod 13) :=
      ({1, 4} : Finset (ZMod 5)) ×ˢ (Finset.univ : Finset (ZMod 13))
    (χ (0, 1) ≠ 1 → charSum S₁ χ = 0) ∧
    (χ (0, 1) = 1 → χ (1, 0) = 1 → charSum S₁ χ = (S₁.card : AlgebraicClosure ℚ)) ∧
    (χ (0, 1) = 1 → χ (1, 0) ≠ 1 →
      Polynomial.aeval (charSum S₁ χ) (X ^ 2 + C 13 * X + C (-169) : ℚ[X]) = 0) := by
  intro S₁
  have hsplit : charSum S₁ χ = (χ (1, 0) + χ (4, 0)) * ∑ y : ZMod 13, χ (0, y) := by
    rw [charSum_def, Finset.sum_product]
    have hmul : ∀ (x : ZMod 5) (y : ZMod 13), χ (x, y) = χ (x, 0) * χ (0, y) := fun x y ↦ by
      rw [← AddChar.map_add_eq_mul]; congr 1; ext <;> simp
    have h1 : ∀ x : ZMod 5,
        (∑ y : ZMod 13, χ (x, y)) = χ (x, 0) * ∑ y : ZMod 13, χ (0, y) := fun x ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ hmul x y
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Finset.sum_mul, Finset.sum_pair (by decide)]
  let χy : AddChar (ZMod 13) (AlgebraicClosure ℚ) :=
    { toFun := fun y ↦ χ (0, y), map_zero_eq_one' := χ.map_zero_eq_one
      map_add_eq_mul' := fun a b ↦ by
        rw [← AddChar.map_add_eq_mul, Prod.mk_add_mk, add_zero] }
  have hsum_y_eq : χ (0, 1) = 1 → ∑ y : ZMod 13, χ (0, y) = 13 := fun hy ↦ by
    have h1 : ∀ y : ZMod 13, χ (0, y) = 1 := fun y ↦ by
      have hy0 : ((0 : ZMod 5), y) = y.val • ((0 : ZMod 5), (1 : ZMod 13)) := by ext <;> simp
      rw [hy0, AddChar.map_nsmul_eq_pow, hy, one_pow]
    simp [Finset.sum_congr rfl fun y _ ↦ h1 y, ZMod.card 13]
  refine ⟨fun hy ↦ ?_, fun hy hx ↦ ?_, fun hy hx ↦ ?_⟩
  · rw [hsplit]
    change (χ (1, 0) + χ (4, 0)) * (∑ y : ZMod 13, χy y) = 0
    rw [sum_zmod_addChar_eq_zero χy hy, mul_zero]
  · have h4 : χ (4, 0) = 1 := by
      rw [show ((4 : ZMod 5), (0 : ZMod 13)) = (4 : ℕ) • ((1 : ZMod 5), (0 : ZMod 13)) from
        by decide, AddChar.map_nsmul_eq_pow, hx, one_pow]
    rw [hsplit, hsum_y_eq hy, hx, h4]
    have hcard : S₁.card = 26 := by decide
    rw [hcard]; norm_num
  · set ζ : AlgebraicClosure ℚ := χ (1, 0)
    have h5 : ζ ^ 5 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow,
        show (5 : ℕ) • ((1 : ZMod 5), (0 : ZMod 13)) = 0 from by decide, AddChar.map_zero_eq_one]
    have h4 : χ (4, 0) = ζ ^ 4 := by
      rw [show ((4 : ZMod 5), (0 : ZMod 13)) = (4 : ℕ) • ((1 : ZMod 5), (0 : ZMod 13)) from
        by decide, AddChar.map_nsmul_eq_pow]
    have hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
      have hm : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
        calc _ = ζ ^ 5 - 1 := by ring
          _ = 0 := by rw [h5, sub_self]
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hx)
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, Polynomial.aeval_X]
    rw [hsplit, hsum_y_eq hy, h4]
    linear_combination 169 * (2 + ζ ^ 3) * h5 + 169 * hsum

private lemma charSum_S2_spec (χ : AddChar (ZMod 5 × ZMod 13) (AlgebraicClosure ℚ)) :
    let S₂ : Finset (ZMod 5 × ZMod 13) :=
      (Finset.univ : Finset (ZMod 5)) ×ˢ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13))
    (χ (1, 0) ≠ 1 → charSum S₂ χ = 0) ∧
    (χ (1, 0) = 1 → χ (0, 1) = 1 → charSum S₂ χ = (S₂.card : AlgebraicClosure ℚ)) ∧
    (χ (1, 0) = 1 → χ (0, 1) ≠ 1 →
      Polynomial.aeval (charSum S₂ χ) (X ^ 2 + C 5 * X + C (-75) : ℚ[X]) = 0) := by
  intro S₂
  have hsplit : charSum S₂ χ = (∑ x : ZMod 5, χ (x, 0)) *
      ∑ y ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)), χ (0, y) := by
    rw [charSum_def, Finset.sum_product]
    have hmul : ∀ (x : ZMod 5) (y : ZMod 13), χ (x, y) = χ (x, 0) * χ (0, y) := fun x y ↦ by
      rw [← AddChar.map_add_eq_mul]; congr 1; ext <;> simp
    have h1 : ∀ x : ZMod 5,
        (∑ y ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)), χ (x, y)) =
          χ (x, 0) * ∑ y ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)), χ (0, y) := fun x ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ hmul x y
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Finset.sum_mul]
  let χx : AddChar (ZMod 5) (AlgebraicClosure ℚ) :=
    { toFun := fun x ↦ χ (x, 0), map_zero_eq_one' := χ.map_zero_eq_one
      map_add_eq_mul' := fun a b ↦ by
        rw [← AddChar.map_add_eq_mul, Prod.mk_add_mk, add_zero] }
  have hsum_x_eq : χ (1, 0) = 1 → ∑ x : ZMod 5, χ (x, 0) = 5 := fun hx ↦ by
    have h1 : ∀ x : ZMod 5, χ (x, 0) = 1 := fun x ↦ by
      have hx0 : (x, (0 : ZMod 13)) = x.val • ((1 : ZMod 5), (0 : ZMod 13)) := by ext <;> simp
      rw [hx0, AddChar.map_nsmul_eq_pow, hx, one_pow]
    simp [Finset.sum_congr rfl fun x _ ↦ h1 x, ZMod.card 5]
  have hpow_y : ∀ y : ZMod 13, χ (0, y) = (χ (0, 1)) ^ y.val := fun y ↦ by
    rw [← AddChar.map_nsmul_eq_pow]; congr 1; ext <;> simp
  refine ⟨fun hx ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩
  · rw [hsplit]
    change (∑ x : ZMod 5, χx x) * _ = 0
    rw [sum_zmod_addChar_eq_zero χx hx, zero_mul]
  · have h1 : ∀ y : ZMod 13, χ (0, y) = 1 := fun y ↦ by rw [hpow_y, hy, one_pow]
    rw [hsplit, hsum_x_eq hx, Finset.sum_congr rfl fun y _ ↦ h1 y]
    have hcard : S₂.card = 30 := by decide
    have hsub : ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)).card = 6 := by decide
    rw [hcard, Finset.sum_const, hsub, nsmul_eq_mul, mul_one]
    norm_num
  · set η : AlgebraicClosure ℚ := χ (0, 1)
    have h13 : η ^ 13 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow,
        show (13 : ℕ) • ((0 : ZMod 5), (1 : ZMod 13)) = 0 from by decide, AddChar.map_zero_eq_one]
    have hsum : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 + η ^ 5 + η ^ 6 + η ^ 7 +
        η ^ 8 + η ^ 9 + η ^ 10 + η ^ 11 + η ^ 12 = 0 := by
      have hm : (η - 1) * (1 + η + η ^ 2 + η ^ 3 + η ^ 4 + η ^ 5 + η ^ 6 +
          η ^ 7 + η ^ 8 + η ^ 9 + η ^ 10 + η ^ 11 + η ^ 12) = 0 := by
        calc _ = η ^ 13 - 1 := by ring
          _ = 0 := by rw [h13, sub_self]
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hy)
    have hys : ∑ y ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)), χ (0, y) =
        η + η ^ 3 + η ^ 4 + η ^ 9 + η ^ 10 + η ^ 12 := by
      simp_rw [hpow_y]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton,
        show (1 : ZMod 13).val = 1 from rfl, show (3 : ZMod 13).val = 3 from rfl,
        show (4 : ZMod 13).val = 4 from rfl, show (9 : ZMod 13).val = 9 from rfl,
        show (10 : ZMod 13).val = 10 from rfl, show (12 : ZMod 13).val = 12 from rfl]
      ring
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, Polynomial.aeval_X]
    rw [hsplit, hsum_x_eq hx, hys]
    have h13_zero : η ^ 13 - 1 = 0 := sub_eq_zero.mpr h13
    have ht : (η + η ^ 3 + η ^ 4 + η ^ 9 + η ^ 10 + η ^ 12) ^ 2 +
        (η + η ^ 3 + η ^ 4 + η ^ 9 + η ^ 10 + η ^ 12) - 3 = 0 := by
      linear_combination (6 + 2 * η + 2 * η ^ 2 + 2 * η ^ 3 + η ^ 5 + 2 * η ^ 6 +
        η ^ 7 + 2 * η ^ 8 + 2 * η ^ 9 + η ^ 11) * h13_zero + 3 * hsum
    linear_combination 25 * ht

/-- Counterexample to the literal statement of Proposition 21.1 (`\label{prop:same-type}`,
`Spec_Clay.tex:1693–1700`): on $G = \mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/13\mathbb{Z}$ over
$\mathbb{Q}$, the connected symmetric Cayley graphs for
$S_1 = \{1, 4\} \times \mathbb{Z}/13\mathbb{Z}$ and
$S_2 = \mathbb{Z}/5\mathbb{Z} \times \{1, 3, 4, 9, 10, 12\}$ both have Galois-orbit size multiset
$\{1, 1, 2\}$, yet their rational spectral algebras are non-isomorphic (their quadratic factors
are $\mathbb{Q}(\sqrt{5})$ and $\mathbb{Q}(\sqrt{13})$). -/
theorem erratum_prop_same_type_orbit_sizes_false :
    let S₁ : Finset (ZMod 5 × ZMod 13) :=
      ({1, 4} : Finset (ZMod 5)) ×ˢ (Finset.univ : Finset (ZMod 13))
    let S₂ : Finset (ZMod 5 × ZMod 13) :=
      (Finset.univ : Finset (ZMod 5)) ×ˢ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13))
    IsSymmetricConnectionSet (S₁ : Set (ZMod 5 × ZMod 13)) ∧
    IsSymmetricConnectionSet (S₂ : Set (ZMod 5 × ZMod 13)) ∧
    (addCayley (S₁ : Set (ZMod 5 × ZMod 13))).Connected ∧
    (addCayley (S₂ : Set (ZMod 5 × ZMod 13))).Connected ∧
    (orbitPartition ℚ (ZMod 5 × ZMod 13) S₁).val.map Finset.card = {1, 1, 2} ∧
    (orbitPartition ℚ (ZMod 5 × ZMod 13) S₂).val.map Finset.card = {1, 1, 2} ∧
    IsEmpty (spectralAlgebra ℚ (addCayley (S₁ : Set (ZMod 5 × ZMod 13))) ≃ₐ[ℚ]
      spectralAlgebra ℚ (addCayley (S₂ : Set (ZMod 5 × ZMod 13)))) := by
  classical
  intro S₁ S₂
  have hS₁_sym : IsSymmetricConnectionSet (S₁ : Set (ZMod 5 × ZMod 13)) :=
    isSymmetricConnectionSet_of_finset S₁ (by decide) (by decide)
  have hS₂_sym : IsSymmetricConnectionSet (S₂ : Set (ZMod 5 × ZMod 13)) :=
    isSymmetricConnectionSet_of_finset S₂ (by decide) (by decide)
  have hgen : ∀ (T : Finset (ZMod 5 × ZMod 13)),
      IsSymmetricConnectionSet (T : Set (ZMod 5 × ZMod 13)) →
      ((1 : ZMod 5), (0 : ZMod 13)) ∈ AddSubgroup.closure (T : Set (ZMod 5 × ZMod 13)) →
      ((0 : ZMod 5), (1 : ZMod 13)) ∈ AddSubgroup.closure (T : Set (ZMod 5 × ZMod 13)) →
      (addCayley (T : Set (ZMod 5 × ZMod 13))).Connected := fun T hT h10 h01 ↦ by
    refine (connected_addCayley_iff_closure_eq_top hT).mpr (eq_top_iff.mpr fun g _ ↦ ?_)
    have hg : g = g.1.val • ((1 : ZMod 5), (0 : ZMod 13)) +
        g.2.val • ((0 : ZMod 5), (1 : ZMod 13)) := by ext <;> simp
    exact hg ▸ add_mem (nsmul_mem h10 _) (nsmul_mem h01 _)
  have hconn₁ : (addCayley (S₁ : Set (ZMod 5 × ZMod 13))).Connected := hgen S₁ hS₁_sym
    (AddSubgroup.subset_closure (Finset.mem_coe.mpr (by decide))) (by
      have h10 := AddSubgroup.subset_closure (Finset.mem_coe.mpr (by decide : (1, 0) ∈ S₁))
      have h11 := AddSubgroup.subset_closure (Finset.mem_coe.mpr (by decide : (1, 1) ∈ S₁))
      simpa using sub_mem h11 h10)
  have hconn₂ : (addCayley (S₂ : Set (ZMod 5 × ZMod 13))).Connected := hgen S₂ hS₂_sym (by
      have h01 := AddSubgroup.subset_closure (Finset.mem_coe.mpr (by decide : (0, 1) ∈ S₂))
      have h11 := AddSubgroup.subset_closure (Finset.mem_coe.mpr (by decide : (1, 1) ∈ S₂))
      simpa using sub_mem h11 h01)
    (AddSubgroup.subset_closure (Finset.mem_coe.mpr (by decide)))
  obtain ⟨ζ₅, hζ₅_rt⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 5 (AlgebraicClosure ℚ))
    (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (by decide : (5).totient ≠ 0))
  have hζ₅ : IsPrimitiveRoot ζ₅ 5 := Polynomial.isRoot_cyclotomic_iff.mp hζ₅_rt
  obtain ⟨η₁₃, hη₁₃_rt⟩ :=
    IsAlgClosed.exists_root (Polynomial.cyclotomic 13 (AlgebraicClosure ℚ))
      (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (by decide : (13).totient ≠ 0))
  have hη₁₃ : IsPrimitiveRoot η₁₃ 13 := Polynomial.isRoot_cyclotomic_iff.mp hη₁₃_rt
  let mkChar (ζ η : AlgebraicClosure ℚ) (hζ : ζ ^ 5 = 1) (hη : η ^ 13 = 1) :
      AddChar (ZMod 5 × ZMod 13) (AlgebraicClosure ℚ) :=
    { toFun := fun g ↦ ζ ^ g.1.val * η ^ g.2.val, map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by
        simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add]
        rw [pow_eq_pow_of_modEq (Nat.mod_modEq _ 5) hζ,
          pow_eq_pow_of_modEq (Nat.mod_modEq _ 13) hη, pow_add, pow_add]; ring }
  let χ₅ := mkChar ζ₅ 1 hζ₅.pow_eq_one (one_pow 13)
  let χ₁₃ := mkChar 1 η₁₃ (one_pow 5) hη₁₃.pow_eq_one
  have hχ₅_01 : χ₅ (0, 1) = 1 := by simp [χ₅, mkChar]
  have hχ₅_10 : χ₅ (1, 0) ≠ 1 := by
    simpa [χ₅, mkChar, show (1 : ZMod 5).val = 1 from rfl] using hζ₅.ne_one (by decide)
  have hχ₁₃_10 : χ₁₃ (1, 0) = 1 := by simp [χ₁₃, mkChar]
  have hχ₁₃_01 : χ₁₃ (0, 1) ≠ 1 := by
    simpa [χ₁₃, mkChar, show (1 : ZMod 13).val = 1 from rfl] using hη₁₃.ne_one (by decide)
  obtain ⟨hp₁_mon, hp₁_irr⟩ := irreducible_quad_of_disc (b := 13) (c := -169) fun q h ↦ by
    apply rat_sq_ne_of_prime_dvd (by decide) (by decide : 5 ∣ 845)
      (by decide : ¬ (5 ^ 2 ∣ 845)) q
    rw [h]; norm_num
  obtain ⟨hp₂_mon, hp₂_irr⟩ := irreducible_quad_of_disc (b := 5) (c := -75) fun q h ↦ by
    apply rat_sq_ne_of_prime_dvd (by decide) (by decide : 13 ∣ 325)
      (by decide : ¬ (13 ^ 2 ∣ 325)) q
    rw [h]; norm_num
  obtain ⟨horb₁, hmem₁, hmp₁, hdeg₁⟩ := orbitPartition_spec_of_quad S₁ (by decide) hp₁_mon hp₁_irr
    (fun χ ↦ by
      rcases charSum_S1_spec χ with ⟨h0, h1, h2⟩
      by_cases hy : χ (0, 1) = 1
      · by_cases hx : χ (1, 0) = 1
        · exact Or.inr (Or.inl (h1 hy hx))
        · exact Or.inr (Or.inr (h2 hy hx))
      · exact Or.inl (h0 hy))
    χ₁₃ χ₅ ((charSum_S1_spec χ₁₃).1 hχ₁₃_01) ((charSum_S1_spec χ₅).2.2 hχ₅_01 hχ₅_10)
  obtain ⟨horb₂, _, hmp₂, hdeg₂⟩ := orbitPartition_spec_of_quad S₂ (by decide) hp₂_mon hp₂_irr
    (fun χ ↦ by
      rcases charSum_S2_spec χ with ⟨h0, h1, h2⟩
      by_cases hx : χ (1, 0) = 1
      · by_cases hy : χ (0, 1) = 1
        · exact Or.inr (Or.inl (h1 hx hy))
        · exact Or.inr (Or.inr (h2 hx hy))
      · exact Or.inl (h0 hx))
    χ₅ χ₁₃ ((charSum_S2_spec χ₅).1 hχ₅_10) ((charSum_S2_spec χ₁₃).2.2 hχ₁₃_10 hχ₁₃_01)
  refine ⟨hS₁_sym, hS₂_sym, hconn₁, hconn₂, horb₁, horb₂, ⟨fun Φ ↦ ?_⟩⟩
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card (ZMod 5 × ZMod 13)) := by
    rw [ringChar.eq_zero]; exact zero_dvd_iff.not.mpr Fintype.card_ne_zero
  obtain ⟨e, he⟩ := (spectralAlgebra_algEquiv_iff_exists_orbitPartition_equiv ℚ hS₁_sym hS₂_sym
    hchar).mp ⟨Φ⟩
  obtain ⟨ψ⟩ := he ⟨_, hmem₁⟩
  have hfin_quot : ∀ {f : ℚ[X]}, f ≠ 0 →
      Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {f}) = f.natDegree := fun {f} hf ↦ by
    change Module.finrank ℚ (AdjoinRoot f) = f.natDegree
    rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim]
  have hfin_eq : (orbitMinpoly ℚ (ZMod 5 × ZMod 13) S₁
      (galoisOrbit ℚ (charSum S₁ χ₅))).natDegree =
      (orbitMinpoly ℚ (ZMod 5 × ZMod 13) S₂ (e ⟨_, hmem₁⟩).1).natDegree := by
    rw [← hfin_quot (monic_orbitMinpoly hmem₁).ne_zero,
      ← hfin_quot (monic_orbitMinpoly (e ⟨_, hmem₁⟩).2).ne_zero]
    exact ψ.toLinearEquiv.finrank_eq
  have hp₁_deg : (X ^ 2 + C 13 * X + C (-169) : ℚ[X]).natDegree = 2 := by
    simp only [map_neg, map_ofNat]; compute_degree!
  rcases hdeg₂ (e ⟨_, hmem₁⟩).1 (e ⟨_, hmem₁⟩).2 with heq₂ | hdeg_one
  · exact not_algEquiv_quad_13_169_5_75.false
      ((Ideal.quotientEquivAlgOfEq ℚ (by rw [hmp₁])).symm.trans
        (ψ.trans (Ideal.quotientEquivAlgOfEq ℚ (by rw [heq₂, hmp₂]))))
  · rw [hmp₁, hp₁_deg, hdeg_one] at hfin_eq; omega

private lemma adjMatrix_addCayley_mulVec_apply {K G : Type*} [CommRing K] [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (v : G → K) (x : G) :
    ((addCayley (S : Set G)).adjMatrix K *ᵥ v) x = ∑ s ∈ S, v (x + s) := by
  classical
  rw [adjMatrix_addCayley_eq_sum_translationMatrix K S hS, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, translationMatrix_apply, ite_mul,
    one_mul, zero_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (x + s)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private lemma aeval_X_sub_C_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (c : ℚ) (v : V → ℚ) :
    (Polynomial.aeval A (X - C c)) *ᵥ v = 0 ↔ ∀ x, (A *ᵥ v) x = c * v x := by
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, funext_iff,
    Pi.smul_apply, smul_eq_mul, sub_eq_zero]

private lemma zmod12_primitive_root_identities {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 12) :
    ζ ^ 4 = ζ ^ 2 - 1 ∧ ζ ^ 6 = -1 ∧ ζ ^ 12 = 1 := by
  have h12 : ζ ^ 12 = 1 := hζ.pow_eq_one
  have hsq6 : (ζ ^ 6) ^ 2 = 1 := by
    calc (ζ ^ 6) ^ 2 = ζ ^ 12 := by ring
      _ = 1 := h12
  have h6_ne : ζ ^ 6 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have h6 : ζ ^ 6 = -1 := (sq_eq_one_iff.mp hsq6).resolve_left h6_ne
  have hζ2_ne_neg1 : ζ ^ 2 + 1 ≠ 0 := by
    intro h
    have h2 : ζ ^ 2 = -1 := eq_neg_of_add_eq_zero_left h
    have h4 : ζ ^ 4 = 1 := by
      calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h2]; ring
    exact hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide) h4
  have hmul : (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = 0 := by
    calc (ζ ^ 2 + 1) * (ζ ^ 4 - ζ ^ 2 + 1) = ζ ^ 6 + 1 := by ring
      _ = 0 := by rw [h6]; ring
  have hquad : ζ ^ 4 - ζ ^ 2 + 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hζ2_ne_neg1
  have h4 : ζ ^ 4 = ζ ^ 2 - 1 := by linear_combination hquad
  exact ⟨h4, h6, h12⟩

private lemma adjMatrix_eq_of_addCayley_set_eq {K G : Type*} [Semiring K] [AddCommGroup G]
    {S T : Set G} [DecidableRel (addCayley S).Adj] [DecidableRel (addCayley T).Adj]
    (h : S = T) :
    (addCayley S).adjMatrix K = (addCayley T).adjMatrix K := by
  ext u v
  simp only [adjMatrix_apply]
  by_cases h1 : (addCayley S).Adj u v <;> by_cases h2 : (addCayley T).Adj u v
  · simp [h1, h2]
  · exfalso; apply h2; simpa [addCayley_adj, h] using h1
  · exfalso; apply h1; simpa [addCayley_adj, h] using h2
  · simp [h1, h2]

private noncomputable def spectralAlgebraEquivOfAddCayleyEq (K : Type*) [Field K]
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {S T : Set G}
    [DecidableRel (addCayley S).Adj] [DecidableRel (addCayley T).Adj] (h : S = T) :
    spectralAlgebra K (addCayley S) ≃ₐ[K] spectralAlgebra K (addCayley T) :=
  Subalgebra.equivOfEq _ _ (by
    rw [spectralAlgebra_def, spectralAlgebra_def, adjMatrix_eq_of_addCayley_set_eq (K := K) h])

private def zmod12Vec₁Int (i : Fin 6) (x : ZMod 12) : ℤ := match i.val, x.val with
  | 0, _ => 1
  | 1, 0 | 1, 6 => 2 | 1, 1 | 1, 5 | 1, 7 | 1, 11 => 1
  | 1, 2 | 1, 4 | 1, 8 | 1, 10 => -1 | 1, _ => -2
  | 2, 0 | 2, 4 | 2, 8 => 1 | 2, 2 | 2, 6 | 2, 10 => -1 | 2, _ => 0
  | 3, 0 | 3, 3 | 3, 6 | 3, 9 => 2 | 3, _ => -1
  | 4, 0 | 4, 2 | 4, 4 | 4, 6 | 4, 8 | 4, 10 => 1 | 4, _ => -1
  | _, 0 => 2 | _, 2 | _, 10 => 1 | _, 4 | _, 8 => -1 | _, 6 => -2 | _, _ => 0

private def zmod12Vec₁ (i : Fin 6) (x : ZMod 12) : ℚ := (zmod12Vec₁Int i x : ℚ)

private lemma zmod12Vec₁Int_eigen :
    (∀ x : ZMod 12,
      zmod12Vec₁Int 0 (x + 1) + zmod12Vec₁Int 0 (x + (-1)) = 2 * zmod12Vec₁Int 0 x) ∧
    (∀ x : ZMod 12,
      zmod12Vec₁Int 1 (x + 1) + zmod12Vec₁Int 1 (x + (-1)) = 1 * zmod12Vec₁Int 1 x) ∧
    (∀ x : ZMod 12,
      zmod12Vec₁Int 2 (x + 1) + zmod12Vec₁Int 2 (x + (-1)) = 0 * zmod12Vec₁Int 2 x) ∧
    (∀ x : ZMod 12,
      zmod12Vec₁Int 3 (x + 1) + zmod12Vec₁Int 3 (x + (-1)) = (-1) * zmod12Vec₁Int 3 x) ∧
    (∀ x : ZMod 12,
      zmod12Vec₁Int 4 (x + 1) + zmod12Vec₁Int 4 (x + (-1)) = (-2) * zmod12Vec₁Int 4 x) ∧
    (∀ x : ZMod 12,
      (zmod12Vec₁Int 5 (x + 1 + 1) + zmod12Vec₁Int 5 (x + 1 + (-1))) +
        (zmod12Vec₁Int 5 (x + (-1) + 1) + zmod12Vec₁Int 5 (x + (-1) + (-1))) -
        3 * zmod12Vec₁Int 5 x = 0) := by
  decide

private lemma zmod12Vec₁_eigen :
    (∀ x : ZMod 12, zmod12Vec₁ 0 (x + 1) + zmod12Vec₁ 0 (x + (-1)) = 2 * zmod12Vec₁ 0 x) ∧
    (∀ x : ZMod 12, zmod12Vec₁ 1 (x + 1) + zmod12Vec₁ 1 (x + (-1)) = 1 * zmod12Vec₁ 1 x) ∧
    (∀ x : ZMod 12, zmod12Vec₁ 2 (x + 1) + zmod12Vec₁ 2 (x + (-1)) = 0 * zmod12Vec₁ 2 x) ∧
    (∀ x : ZMod 12, zmod12Vec₁ 3 (x + 1) + zmod12Vec₁ 3 (x + (-1)) = (-1) * zmod12Vec₁ 3 x) ∧
    (∀ x : ZMod 12, zmod12Vec₁ 4 (x + 1) + zmod12Vec₁ 4 (x + (-1)) = (-2) * zmod12Vec₁ 4 x) ∧
    (∀ x : ZMod 12,
      (zmod12Vec₁ 5 (x + 1 + 1) + zmod12Vec₁ 5 (x + 1 + (-1))) +
        (zmod12Vec₁ 5 (x + (-1) + 1) + zmod12Vec₁ 5 (x + (-1) + (-1))) -
        3 * zmod12Vec₁ 5 x = 0) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [zmod12Vec₁]; exact_mod_cast zmod12Vec₁Int_eigen.1 x
  · simp only [zmod12Vec₁]; exact_mod_cast zmod12Vec₁Int_eigen.2.1 x
  · simp only [zmod12Vec₁]; exact_mod_cast zmod12Vec₁Int_eigen.2.2.1 x
  · simp only [zmod12Vec₁]; exact_mod_cast zmod12Vec₁Int_eigen.2.2.2.1 x
  · simp only [zmod12Vec₁]; exact_mod_cast zmod12Vec₁Int_eigen.2.2.2.2.1 x
  · simp only [zmod12Vec₁]; exact_mod_cast zmod12Vec₁Int_eigen.2.2.2.2.2 x

private def zmod12Vec₂Int (i : Fin 3) (x : ZMod 12) : ℤ := match i.val, x.val with
  | 0, _ => 1
  | 1, 0 => 1 | 1, 6 => -1 | 1, _ => 0
  | _, 0 | _, 6 => 1 | _, 3 | _, 9 => -1 | _, _ => 0

private def zmod12Vec₂ (i : Fin 3) (x : ZMod 12) : ℚ := (zmod12Vec₂Int i x : ℚ)

private lemma zmod12Vec₂Int_eigen :
    (∀ x : ZMod 12,
      zmod12Vec₂Int 0 (x + 3) + zmod12Vec₂Int 0 (x + (-3)) = 2 * zmod12Vec₂Int 0 x) ∧
    (∀ x : ZMod 12,
      zmod12Vec₂Int 1 (x + 3) + zmod12Vec₂Int 1 (x + (-3)) = 0 * zmod12Vec₂Int 1 x) ∧
    (∀ x : ZMod 12,
      zmod12Vec₂Int 2 (x + 3) + zmod12Vec₂Int 2 (x + (-3)) = (-2) * zmod12Vec₂Int 2 x) := by
  decide

private lemma zmod12Vec₂_eigen :
    (∀ x : ZMod 12, zmod12Vec₂ 0 (x + 3) + zmod12Vec₂ 0 (x + (-3)) = 2 * zmod12Vec₂ 0 x) ∧
    (∀ x : ZMod 12, zmod12Vec₂ 1 (x + 3) + zmod12Vec₂ 1 (x + (-3)) = 0 * zmod12Vec₂ 1 x) ∧
    (∀ x : ZMod 12,
      zmod12Vec₂ 2 (x + 3) + zmod12Vec₂ 2 (x + (-3)) = (-2) * zmod12Vec₂ 2 x) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [zmod12Vec₂]; exact_mod_cast zmod12Vec₂Int_eigen.1 x
  · simp only [zmod12Vec₂]; exact_mod_cast zmod12Vec₂Int_eigen.2.1 x
  · simp only [zmod12Vec₂]; exact_mod_cast zmod12Vec₂Int_eigen.2.2 x

/-- Example 21.2 (`\label{sec:multiple}`): on $\mathbb{Z}/12\mathbb{Z}$, the connection sets
$S_1 = \{1, -1\}$ and $S_2 = \{3, -3\}$ yield non-isomorphic rational spectral algebras of
dimensions $7$ ($64$ idempotents) and $3$ ($8$ idempotents), respectively. -/
theorem example_ZMod12_non_isomorphic :
    let S₁ : Finset (ZMod 12) := {1, -1}
    let S₂ : Finset (ZMod 12) := {3, -3}
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₁ : Set (ZMod 12)))) = 7 ∧
    (orbitPartition ℚ (ZMod 12) S₁).card = 6 ∧
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₂ : Set (ZMod 12)))) = 3 ∧
    (orbitPartition ℚ (ZMod 12) S₂).card = 3 ∧
    IsEmpty (spectralAlgebra ℚ (addCayley (S₁ : Set (ZMod 12))) ≃ₐ[ℚ]
      spectralAlgebra ℚ (addCayley (S₂ : Set (ZMod 12)))) := by
  classical
  intro S₁ S₂
  have hS₁_coe : (S₁ : Set (ZMod 12)) = ({(1 : ZMod 12), -1} : Set (ZMod 12)) := by simp [S₁]
  have hS₂_coe : (S₂ : Set (ZMod 12)) = ({(3 : ZMod 12), -3} : Set (ZMod 12)) := by simp [S₂]
  have hdim₁ : Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₁ : Set (ZMod 12)))) = 7 := by
    have h := cyclic_twoElement_finrank_eq (by decide : 3 ≤ 12) (1 : ZMod 12) (by decide)
    rw [show 12 / Nat.gcd (1 : ZMod 12).val 12 / 2 + 1 = 7 by decide] at h
    rw [(spectralAlgebraEquivOfAddCayleyEq ℚ hS₁_coe).toLinearEquiv.finrank_eq]
    exact h
  have hdim₂ : Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₂ : Set (ZMod 12)))) = 3 := by
    have h := cyclic_twoElement_finrank_eq (by decide : 3 ≤ 12) (3 : ZMod 12) (by decide)
    rw [show 12 / Nat.gcd (3 : ZMod 12).val 12 / 2 + 1 = 3 by decide] at h
    rw [(spectralAlgebraEquivOfAddCayleyEq ℚ hS₂_coe).toLinearEquiv.finrank_eq]
    exact h
  have hS₁_sym : IsSymmetricConnectionSet (S₁ : Set (ZMod 12)) :=
    isSymmetricConnectionSet_of_finset S₁ (by decide) (by decide)
  have hS₂_sym : IsSymmetricConnectionSet (S₂ : Set (ZMod 12)) :=
    isSymmetricConnectionSet_of_finset S₂ (by decide) (by decide)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)
  have hζ : IsPrimitiveRoot ζ 12 := Complex.isPrimitiveRoot_exp 12 (by decide)
  obtain ⟨h4, h6, h12⟩ := zmod12_primitive_root_identities hζ
  have h5 : ζ ^ 5 = ζ ^ 3 - ζ := by
    calc ζ ^ 5 = ζ ^ 4 * ζ := by ring
      _ = ζ ^ 3 - ζ := by rw [h4]; ring
  have h7 : ζ ^ 7 = -ζ := by
    calc ζ ^ 7 = ζ ^ 6 * ζ := by ring
      _ = -ζ := by rw [h6]; ring
  have h8 : ζ ^ 8 = -ζ ^ 2 := by
    calc ζ ^ 8 = ζ ^ 6 * ζ ^ 2 := by ring
      _ = -ζ ^ 2 := by rw [h6]; ring
  have h9 : ζ ^ 9 = -ζ ^ 3 := by
    calc ζ ^ 9 = ζ ^ 6 * ζ ^ 3 := by ring
      _ = -ζ ^ 3 := by rw [h6]; ring
  have h10 : ζ ^ 10 = 1 - ζ ^ 2 := by
    calc ζ ^ 10 = ζ ^ 6 * ζ ^ 4 := by ring
      _ = 1 - ζ ^ 2 := by rw [h6, h4]; ring
  have h11 : ζ ^ 11 = ζ - ζ ^ 3 := by
    calc ζ ^ 11 = ζ ^ 6 * ζ ^ 5 := by ring
      _ = ζ - ζ ^ 3 := by rw [h6, h5]; ring
  let f₁ : Fin 6 → ℚ[X] := fun i ↦ match i with
    | 0 => X - C 2 | 1 => X - C 1 | 2 => X - C 0
    | 3 => X - C (-1) | 4 => X - C (-2) | 5 => X ^ 2 - 3
  have hirr_q : Irreducible (X ^ 2 - 3 : ℚ[X]) := by
    have hdeg : (X ^ 2 - 3 : ℚ[X]).natDegree = 2 := by compute_degree!
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) fun r hr ↦ ?_
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, sub_eq_zero] at hr
    have hnum : (r.num : ℚ) ^ 2 = 3 * (r.den : ℚ) ^ 2 := by
      have h1 := congrArg (fun x : ℚ ↦ x * (r.den : ℚ) ^ 2) hr
      have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      rw [← Rat.num_div_den r] at h1
      field_simp at h1
      linarith
    have hnum_int : r.num ^ 2 = 3 * (r.den : ℤ) ^ 2 := by exact_mod_cast hnum
    have h3_dvd_num : (3 : ℤ) ∣ r.num :=
      Int.Prime.dvd_pow' (by decide : Nat.Prime 3) ⟨(r.den : ℤ) ^ 2, hnum_int⟩
    obtain ⟨k, hk⟩ := h3_dvd_num
    have hden_int : (r.den : ℤ) ^ 2 = 3 * k ^ 2 := by
      rw [hk] at hnum_int
      linarith
    have h3_dvd_den : (3 : ℤ) ∣ (r.den : ℤ) :=
      Int.Prime.dvd_pow' (by decide : Nat.Prime 3) ⟨k ^ 2, hden_int⟩
    have hcop := r.reduced
    have h3_nat_num : 3 ∣ r.num.natAbs := Int.ofNat_dvd_left.mp ⟨k, hk⟩
    have h3_nat_den : 3 ∣ r.den := Int.natCast_dvd_natCast.mp h3_dvd_den
    exact absurd (Nat.dvd_gcd h3_nat_num h3_nat_den) (by rw [hcop]; decide)
  let hmod (m : ℕ) : ζ ^ m = ζ ^ (m % 12) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq m 12).symm h12
  have hprod₁ : (∏ i : Fin 6, f₁ i) =
      (X - 2) * (X - 1) * X * (X + 1) * (X + 2) * (X ^ 2 - 3) := by
    dsimp [f₁]
    simp only [Fin.prod_univ_six, map_zero, map_neg, map_one, map_ofNat]
    ring
  have haev₁ : Polynomial.aeval ((addCayley (S₁ : Set (ZMod 12))).adjMatrix ℚ)
      (∏ i : Fin 6, f₁ i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS₁_sym _ fun ψ ↦ ?_
    obtain ⟨k, rfl⟩ := zmodAddChar_surjective hζ ψ
    rw [hprod₁]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    have hcs : charSum S₁ (zmodAddChar ζ hζ k) =
        ζ ^ ((k.val * 1) % 12) + ζ ^ ((k.val * 11) % 12) := by
      rw [charSum_def]
      have h1m1 : (1 : ZMod 12) ∉ ({-1} : Finset (ZMod 12)) := by decide
      simp only [S₁, Finset.sum_insert h1m1, Finset.sum_singleton, zmodAddChar_apply]
      rw [show (1 : ZMod 12).val = 1 from rfl, show (-1 : ZMod 12).val = 11 from rfl,
        hmod (k.val * 1), hmod (k.val * 11)]
    have hcs_val : charSum S₁ (zmodAddChar ζ hζ k) = 2 ∨
        charSum S₁ (zmodAddChar ζ hζ k) = 1 ∨
        charSum S₁ (zmodAddChar ζ hζ k) = 0 ∨
        charSum S₁ (zmodAddChar ζ hζ k) = -1 ∨
        charSum S₁ (zmodAddChar ζ hζ k) = -2 ∨
        (charSum S₁ (zmodAddChar ζ hζ k)) ^ 2 = 3 := by
      rw [hcs]
      have hk : k.val < 12 := k.val_lt
      interval_cases k.val
      · left; norm_num
      · right; right; right; right; right
        norm_num [h11]
        calc (ζ + (ζ - ζ ^ 3)) ^ 2 = 4 * ζ ^ 2 - 4 * ζ ^ 4 + ζ ^ 6 := by ring
          _ = 3 := by rw [h4, h6]; ring
      · right; left; norm_num [h10]
      · right; right; left; norm_num [h9]
      · right; right; right; left; norm_num [h4, h8]; ring
      · right; right; right; right; right
        norm_num [h5, h7]
        calc (ζ ^ 3 - ζ + -ζ) ^ 2 = ζ ^ 6 - 4 * ζ ^ 4 + 4 * ζ ^ 2 := by ring
          _ = 3 := by rw [h4, h6]; ring
      · right; right; right; right; left; norm_num [h6]
      · right; right; right; right; right
        norm_num [h5, h7]
        calc (-ζ + (ζ ^ 3 - ζ)) ^ 2 = ζ ^ 6 - 4 * ζ ^ 4 + 4 * ζ ^ 2 := by ring
          _ = 3 := by rw [h4, h6]; ring
      · right; right; right; left; norm_num [h4, h8]; ring
      · right; right; left; norm_num [h9]
      · right; left; norm_num [h10]
      · right; right; right; right; right
        norm_num [h11]
        calc (ζ - ζ ^ 3 + ζ) ^ 2 = 4 * ζ ^ 2 - 4 * ζ ^ 4 + ζ ^ 6 := by ring
          _ = 3 := by rw [h4, h6]; ring
    rcases hcs_val with h | h | h | h | h | h
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
    · rw [h, sub_self, mul_zero]
  have hmulVec₁ : ∀ (v : ZMod 12 → ℚ) (x : ZMod 12),
      ((addCayley (S₁ : Set (ZMod 12))).adjMatrix ℚ *ᵥ v) x = v (x + 1) + v (x + (-1)) := by
    intro v x
    rw [adjMatrix_addCayley_mulVec_apply hS₁_sym v x]
    dsimp only [S₁]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  have hmin₁ : minpoly ℚ ((addCayley (S₁ : Set (ZMod 12))).adjMatrix ℚ) = ∏ i : Fin 6, f₁ i := by
    refine minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec _ f₁ zmod12Vec₁
      (fun i ↦ by
        fin_cases i <;> first | exact Polynomial.monic_X_sub_C _ | (dsimp [f₁]; monicity!))
      (fun i ↦ by
        fin_cases i
        · exact Polynomial.irreducible_X_sub_C 2
        · exact Polynomial.irreducible_X_sub_C 1
        · exact Polynomial.irreducible_X_sub_C 0
        · exact Polynomial.irreducible_X_sub_C (-1)
        · exact Polynomial.irreducible_X_sub_C (-2)
        · exact hirr_q)
      (fun i j hij heq ↦ by
        have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) heq
        fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [f₁] at h0)
      haev₁
      (fun i ↦ by
        fin_cases i
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₁, zmod12Vec₁Int, ZMod.val_zero] at this,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ by
              rw [hmulVec₁]; exact zmod12Vec₁_eigen.1 x⟩
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₁, zmod12Vec₁Int, ZMod.val_zero] at this,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ by
              rw [hmulVec₁]; exact zmod12Vec₁_eigen.2.1 x⟩
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₁, zmod12Vec₁Int, ZMod.val_zero] at this,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ by
              rw [hmulVec₁]; exact zmod12Vec₁_eigen.2.2.1 x⟩
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₁, zmod12Vec₁Int, ZMod.val_zero] at this,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ by
              rw [hmulVec₁]; exact zmod12Vec₁_eigen.2.2.2.1 x⟩
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₁, zmod12Vec₁Int, ZMod.val_zero] at this,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ by
              rw [hmulVec₁]; exact zmod12Vec₁_eigen.2.2.2.2.1 x⟩
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₁, zmod12Vec₁Int, ZMod.val_zero] at this, ?_⟩
          ext x
          have hf5 : f₁ 5 = X ^ 2 - C (3 : ℚ) := by dsimp [f₁]; simp only [map_ofNat]
          rw [hf5, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, pow_two, ← Matrix.mulVec_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [hmulVec₁, hmulVec₁, hmulVec₁]
          exact zmod12Vec₁_eigen.2.2.2.2.2 x)
  have horb₁ : (orbitPartition ℚ (ZMod 12) S₁).card = 6 := by
    have h := card_orbitPartition_eq_of_minpoly_eq_prod ℚ hS₁_sym (by simp) f₁
      (fun i ↦ by
        fin_cases i
        · exact Polynomial.irreducible_X_sub_C 2
        · exact Polynomial.irreducible_X_sub_C 1
        · exact Polynomial.irreducible_X_sub_C 0
        · exact Polynomial.irreducible_X_sub_C (-1)
        · exact Polynomial.irreducible_X_sub_C (-2)
        · exact hirr_q)
      hmin₁
    simpa using h
  let r₂ : Fin 3 → ℚ := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => -2
  let f₂ : Fin 3 → ℚ[X] := fun i ↦ X - C (r₂ i)
  have hr₂ : Function.Injective r₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [r₂] at hij; norm_num at hij)
  have hprod₂ : (∏ i : Fin 3, f₂ i) = (X - 2) * X * (X + 2) := by
    dsimp [f₂, r₂]
    simp only [Fin.prod_univ_three, map_zero, map_neg, map_ofNat]
    ring
  have haev₂ : Polynomial.aeval ((addCayley (S₂ : Set (ZMod 12))).adjMatrix ℚ)
      (∏ i : Fin 3, f₂ i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS₂_sym _ fun ψ ↦ ?_
    obtain ⟨k, rfl⟩ := zmodAddChar_surjective hζ ψ
    rw [hprod₂]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have hcs : charSum S₂ (zmodAddChar ζ hζ k) =
        ζ ^ ((k.val * 3) % 12) + ζ ^ ((k.val * 9) % 12) := by
      rw [charSum_def]
      have h3m3 : (3 : ZMod 12) ∉ ({-3} : Finset (ZMod 12)) := by decide
      simp only [S₂, Finset.sum_insert h3m3, Finset.sum_singleton, zmodAddChar_apply]
      rw [show (3 : ZMod 12).val = 3 from rfl, show (-3 : ZMod 12).val = 9 from rfl,
        hmod (k.val * 3), hmod (k.val * 9)]
    have hcs_val : charSum S₂ (zmodAddChar ζ hζ k) = 2 ∨
        charSum S₂ (zmodAddChar ζ hζ k) = 0 ∨
        charSum S₂ (zmodAddChar ζ hζ k) = -2 := by
      rw [hcs]
      have hk : k.val < 12 := k.val_lt
      interval_cases k.val
      · left; norm_num
      · right; left; norm_num [h9]
      · right; right; norm_num [h6]
      · right; left; norm_num [h9]
      · left; norm_num
      · right; left; norm_num [h9]
      · right; right; norm_num [h6]
      · right; left; norm_num [h9]
      · left; norm_num
      · right; left; norm_num [h9]
      · right; right; norm_num [h6]
      · right; left; norm_num [h9]
    rcases hcs_val with h | h | h <;> rw [h] <;> ring
  have hmulVec₂ : ∀ (v : ZMod 12 → ℚ) (x : ZMod 12),
      ((addCayley (S₂ : Set (ZMod 12))).adjMatrix ℚ *ᵥ v) x = v (x + 3) + v (x + (-3)) := by
    intro v x
    rw [adjMatrix_addCayley_mulVec_apply hS₂_sym v x]
    dsimp only [S₂]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  have hmin₂ : minpoly ℚ ((addCayley (S₂ : Set (ZMod 12))).adjMatrix ℚ) = ∏ i : Fin 3, f₂ i := by
    refine minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec _ f₂ zmod12Vec₂
      (fun i ↦ Polynomial.monic_X_sub_C (r₂ i))
      (fun i ↦ Polynomial.irreducible_X_sub_C (r₂ i))
      (fun _ _ hij heq ↦ hij (hr₂ (Polynomial.C_inj.mp (sub_right_inj.mp heq))))
      haev₂
      (fun i ↦ by
        fin_cases i
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₂, zmod12Vec₂Int, ZMod.val_zero] at this,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ by
              rw [hmulVec₂]; exact zmod12Vec₂_eigen.1 x⟩
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₂, zmod12Vec₂Int, ZMod.val_zero] at this,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ by
              rw [hmulVec₂]; exact zmod12Vec₂_eigen.2.1 x⟩
        · refine ⟨fun h ↦ by
              have := congrFun h 0
              simp [zmod12Vec₂, zmod12Vec₂Int, ZMod.val_zero] at this,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ by
              rw [hmulVec₂]; exact zmod12Vec₂_eigen.2.2 x⟩)
  have horb₂ : (orbitPartition ℚ (ZMod 12) S₂).card = 3 := by
    have h := card_orbitPartition_eq_of_minpoly_eq_prod ℚ hS₂_sym (by simp) f₂
      (fun i ↦ Polynomial.irreducible_X_sub_C (r₂ i))
      hmin₂
    simpa using h
  refine ⟨hdim₁, horb₁, hdim₂, horb₂, ⟨fun Φ ↦ ?_⟩⟩
  have hfin := Φ.toLinearEquiv.finrank_eq
  omega

/-- Theorem 21.3 (`\label{thm:max}`): for $N \ge 3$ and every symmetric connection set
$S \subseteq \mathbb{Z}/N\mathbb{Z}$, $\dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(
\mathbb{Z}/N\mathbb{Z}, S)) \le \lfloor N/2 \rfloor + 1$, with equality for the cycle
$S = \{1, -1\}$. -/
theorem finrank_spectralAlgebra_zmod_le_and_eq_cycle {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (S : Finset (ZMod N)) (hS : IsSymmetricConnectionSet (S : Set (ZMod N))) :
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod N)))) ≤ N / 2 + 1 ∧
    Module.finrank ℚ
      (spectralAlgebra ℚ (addCayley ({(1 : ZMod N), -1} : Set (ZMod N)))) = N / 2 + 1 := by
  classical
  have h2tor : (Finset.univ.filter fun x : ZMod N ↦ x = -x).card ≤ 2 := by
    have hsub : Finset.univ.filter (fun x : ZMod N ↦ x = -x) ⊆
        ({0, ((N / 2 : ℕ) : ZMod N)} : Finset (ZMod N)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hadd : x + x = 0 := add_eq_zero_iff_eq_neg.mpr hx.2
      have h2x : N ∣ 2 * x.val := by
        have hv : (x + x).val = 0 := by rw [hadd, ZMod.val_zero]
        rw [ZMod.val_add, ← two_mul] at hv
        exact Nat.dvd_of_mod_eq_zero hv
      obtain ⟨k, hk⟩ := h2x
      have hx_lt : x.val < N := x.val_lt
      have hk_le : k ≤ 1 := by nlinarith
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
      · left; exact (ZMod.val_eq_zero x).mp (by omega)
      · right
        apply ZMod.val_injective N
        rw [ZMod.val_natCast_of_lt (by omega : N / 2 < N)]
        omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hle : Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod N)))) ≤ N / 2 + 1 := by
    simpa [ZMod.card N] using
      finrank_spectralAlgebra_le_half_add_one_of_twoTorsion_le_two ℚ S hS h2tor
  have h2_ne : (2 : ZMod N) * (1 : ZMod N) ≠ 0 := by
    rw [mul_one]
    intro h2
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have heq : Module.finrank ℚ
      (spectralAlgebra ℚ (addCayley ({(1 : ZMod N), -1} : Set (ZMod N)))) = N / 2 + 1 := by
    have h := cyclic_twoElement_finrank_eq hN (1 : ZMod N) h2_ne
    have h1v : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega : N ≠ 1)
    rw [h1v, Nat.gcd_one_left, Nat.div_one] at h
    exact h
  exact ⟨hle, heq⟩

/-- Remark 21.4 (`\label{sec:multiple}`): on $G = \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/4\mathbb{Z}$ of order $8$, the inversion action $\chi \mapsto \chi^{-1}$ on
$\widehat{G}$ has $6$ orbits, exceeding $\lfloor 8/2 \rfloor + 1 = 5$. -/
theorem card_inversion_orbits_zmod2_prod_zmod4 :
    (Finset.univ.image (fun χ : AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ) ↦
      ({χ, -χ} : Finset (AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ))))).card = 6 ∧
    Fintype.card (ZMod 2 × ZMod 4) / 2 + 1 <
      (Finset.univ.image (fun χ : AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ) ↦
        ({χ, -χ} : Finset (AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ))))).card := by
  classical
  obtain ⟨i, hi_root⟩ :=
    IsAlgClosed.exists_root (Polynomial.cyclotomic 4 (AlgebraicClosure ℚ)) (by
      rw [Polynomial.degree_cyclotomic]
      exact_mod_cast (by decide : (4).totient ≠ 0))
  have hi : IsPrimitiveRoot i 4 := Polynomial.isRoot_cyclotomic_iff.mp hi_root
  let fChar : (ZMod 2 × ZMod 4) → AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ) :=
    fun p ↦
      { toFun := fun x ↦ i ^ (2 * p.1.val * x.1.val + p.2.val * x.2.val)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y ↦ by
          rw [← pow_add]
          apply pow_eq_pow_of_modEq _ hi.pow_eq_one
          simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add]
          have h1 : 2 * p.1.val * ((x.1.val + y.1.val) % 2) ≡
              2 * p.1.val * (x.1.val + y.1.val) [MOD 4] := by
            rw [Nat.ModEq]
            have hdiv : x.1.val + y.1.val =
                (x.1.val + y.1.val) % 2 + 2 * ((x.1.val + y.1.val) / 2) :=
              (Nat.mod_add_div _ 2).symm
            have hmul : 2 * p.1.val * (x.1.val + y.1.val) =
                2 * p.1.val * ((x.1.val + y.1.val) % 2) +
                  4 * (p.1.val * ((x.1.val + y.1.val) / 2)) := by
              calc
                2 * p.1.val * (x.1.val + y.1.val)
                    = 2 * p.1.val * ((x.1.val + y.1.val) % 2 +
                        2 * ((x.1.val + y.1.val) / 2)) := by
                      conv_lhs => rw [hdiv]
                _ = _ := by ring
            omega
          have h2 : p.2.val * ((x.2.val + y.2.val) % 4) ≡
              p.2.val * (x.2.val + y.2.val) [MOD 4] :=
            Nat.ModEq.mul_left _ (Nat.mod_modEq _ 4)
          exact (h1.add h2).trans (by ring_nf; exact Nat.ModEq.rfl) }
  have hinj : Function.Injective fChar := by
    intro p q hpq
    have h1 := DFunLike.congr_fun hpq (1, 0)
    have h2 := DFunLike.congr_fun hpq (0, 1)
    have hv12 : (1 : ZMod 2).val = 1 := rfl
    have hv14 : (1 : ZMod 4).val = 1 := rfl
    simp only [fChar, AddChar.coe_mk, hv12, hv14, ZMod.val_zero, mul_one, mul_zero,
      add_zero, zero_add] at h1 h2
    have hp1 : p.1 = q.1 := ZMod.val_injective 2 (by
      have hp1_lt := p.1.val_lt
      have hq1_lt := q.1.val_lt
      have h := hi.pow_inj (by omega : 2 * p.1.val < 4) (by omega : 2 * q.1.val < 4) h1
      omega)
    have hp2 : p.2 = q.2 :=
      ZMod.val_injective 4 (hi.pow_inj (ZMod.val_lt p.2) (ZMod.val_lt q.2) h2)
    exact Prod.ext hp1 hp2
  have hsurj : Function.Surjective fChar := by
    apply Function.Bijective.surjective
    apply (Fintype.bijective_iff_injective_and_card fChar).mpr
    refine ⟨hinj, ?_⟩
    rw [card_addChar_algClosure_eq ℚ (ZMod 2 × ZMod 4) (by norm_num)]
  have hneg : ∀ p : ZMod 2 × ZMod 4, fChar (-p) = -fChar p := by
    intro p
    ext x
    rw [AddChar.neg_apply, AddChar.map_neg_eq_inv]
    change i ^ (2 * (-p.1).val * x.1.val + (-p.2).val * x.2.val) =
      (i ^ (2 * p.1.val * x.1.val + p.2.val * x.2.val))⁻¹
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, hi.pow_eq_one_iff_dvd]
    have h1 : 4 ∣ (2 * (-p.1).val * x.1.val + 2 * p.1.val * x.1.val) := by
      have h2 : 2 ∣ ((-p.1).val + p.1.val) := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
      obtain ⟨k, hk⟩ := h2
      refine ⟨k * x.1.val, ?_⟩
      calc
        2 * (-p.1).val * x.1.val + 2 * p.1.val * x.1.val
            = 2 * ((-p.1).val + p.1.val) * x.1.val := by ring
        _ = 4 * (k * x.1.val) := by rw [hk]; ring
    have h2 : 4 ∣ ((-p.2).val * x.2.val + p.2.val * x.2.val) := by
      have h4 : 4 ∣ ((-p.2).val + p.2.val) := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
      obtain ⟨k, hk⟩ := h4
      refine ⟨k * x.2.val, ?_⟩
      calc
        (-p.2).val * x.2.val + p.2.val * x.2.val
            = ((-p.2).val + p.2.val) * x.2.val := by ring
        _ = 4 * (k * x.2.val) := by rw [hk]; ring
    convert dvd_add h1 h2 using 1
    ring
  have hcard6 : (Finset.univ.image (fun χ : AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ) ↦
      ({χ, -χ} : Finset (AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ))))).card = 6 := by
    have hbij : (Finset.univ.image (fun χ : AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ) ↦
        ({χ, -χ} : Finset (AddChar (ZMod 2 × ZMod 4) (AlgebraicClosure ℚ))))).card =
        (Finset.univ.image (fun p : ZMod 2 × ZMod 4 ↦
          ({p, -p} : Finset (ZMod 2 × ZMod 4)))).card := by
      refine Finset.card_bij (fun s _hs ↦
          Finset.univ.filter fun p : ZMod 2 × ZMod 4 ↦ fChar p ∈ s)
        (fun s hs ↦ ?_) (fun s₁ _hs₁ s₂ _hs₂ heq ↦ ?_) (fun t ht ↦ ?_)
      · rcases Finset.mem_image.mp hs with ⟨χ, _, rfl⟩
        obtain ⟨p, rfl⟩ := hsurj χ
        refine Finset.mem_image.mpr ⟨p, Finset.mem_univ p, ?_⟩
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hneg]
        constructor
        · rintro (rfl | rfl) <;> simp
        · rintro (h | h)
          · exact Or.inl (hinj h)
          · exact Or.inr (hinj h)
      · ext χ
        obtain ⟨p, rfl⟩ := hsurj χ
        have hmem := Finset.ext_iff.mp heq p
        simpa using hmem
      · rcases Finset.mem_image.mp ht with ⟨p, _, rfl⟩
        refine ⟨{fChar p, -fChar p}, Finset.mem_image.mpr ⟨fChar p, Finset.mem_univ _, rfl⟩, ?_⟩
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hneg]
        constructor
        · rintro (h | h)
          · exact Or.inl (hinj h)
          · exact Or.inr (hinj h)
        · rintro (rfl | rfl) <;> simp
    rw [hbij]
    decide
  exact ⟨hcard6, by rw [hcard6]; decide⟩

end MultipleCayleyGraphs

end Papers.arxiv_2609_09222
