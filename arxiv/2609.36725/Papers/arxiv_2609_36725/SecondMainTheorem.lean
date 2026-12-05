module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zili Xu, "Arithmetic Nonexistence
   Conditions for Tight Spherical $5$-Designs", arXiv:2609.36725,
   https://arxiv.org/abs/2609.36725. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2609_36725.DesignLattices
public import Papers.arxiv_2609_36725.MatrixModThree

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Group.Primary.Decomposition

/-!
# Second Arithmetic Nonexistence Theorem for Tight Spherical $5$-Designs

This module formalizes Sections 5.2–5.3 (`\label{lem:three-primary}`,
`\label{lem:symmetric-square-residue}`, `\label{lem:determinant-residue}`, `\label{thm:second}`)
and the $m = 96$ specialization (Section 1) of Zili Xu, *Arithmetic Nonexistence Conditions for
Tight Spherical $5$-Designs* (`arXiv:2609.36725`), under standard Lean axioms.

## Main Results

* `Papers.«arxiv-2609.36725».norm_sq_mod_one_of_mem_sylowSubgroup_three`: Lemma 5.4(i)
  (`\label{lem:three-primary}`), $\langle\alpha,\alpha\rangle \in \tfrac{1}{3} + \mathbb{Z}$ for
  nonzero classes in $\mathrm{Syl}_3(\sqrt{2}\Lambda^*/\Gamma)$ when $m \equiv 0 \pmod{3}$ and
  $\nu_3(m(m + 1)) = 1$.
* `Papers.«arxiv-2609.36725».card_sylowSubgroup_three_eq_three_and_padicValNat_det_eq_one`:
  Lemma 5.4(ii), $|\mathrm{Syl}_3(\sqrt{2}\Lambda^*/\Gamma)| = 3$ and $\nu_3(\det \Lambda) = 1$.
* `Papers.«arxiv-2609.36725».prod_tail_units_modEq_neg_one`: Lemma 5.5
  (`\label{lem:symmetric-square-residue}`, eqs. (5.5)–(5.14)), modulo-$3$ residue constraint on
  orthogonal rational bases of $\Lambda$.
* `Papers.«arxiv-2609.36725».det_div_three_modEq_two`: Lemma 5.6
  (`\label{lem:determinant-residue}`, eqs. (5.15)–(5.17)), $(\det \Lambda)/3 \equiv 2 \pmod{3}$.
* `Papers.«arxiv-2609.36725».not_exists_tightSphericalFiveDesign_of_mod_three_eq_zero`:
  Theorem 1.2 (`\label{thm:second}`), nonexistence of tight spherical $5$-designs in dimension
  $n = (2m + 1)^2 - 2$ when $m > 0$ is even, $m \equiv 0 \pmod{3}$, $\nu_3(m(m + 1)) = 1$,
  $\nu_2(m(m + 1)) \le 5$, and $\nu_p(m(m + 1)) \le 1$ for primes $p \ge 5$,
  $p \not\equiv 1 \pmod{12}$.
* `Papers.«arxiv-2609.36725».not_exists_tightSphericalFiveDesign_ninety_six`: nonexistence at
  $m = 96$.
-/

@[expose] public section

noncomputable section

open Complex Finset Matrix Module Submodule
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2609_36725

/-! ### 1. Lemma 5.4: Squared Norms in the $3$-Primary Subgroup -/

private noncomputable def mkDisc3 {m : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    {α : EuclideanSpace ℝ (Fin (paramN m))} (hα : α ∈ ZLattice.dual (designLattice X)) :
    ZLattice.DiscriminantGroup (gammaLattice X) :=
  Submodule.Quotient.mk ⟨Real.sqrt 2 • α,
    (gammaLattice_le_sqrt_two_dual hX).2
      (Submodule.smul_mem_pointwise_smul α (Real.sqrt 2) _ hα)⟩

private lemma mkDisc3_add {m : ℕ} {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))}
    (hX : IsScaledHalfDesign m X) {α β : EuclideanSpace ℝ (Fin (paramN m))}
    {hα : α ∈ ZLattice.dual (designLattice X)} {hβ : β ∈ ZLattice.dual (designLattice X)} :
    mkDisc3 hX (Submodule.add_mem _ hα hβ) = mkDisc3 hX hα + mkDisc3 hX hβ := by
  dsimp only [mkDisc3]
  rw [← Submodule.Quotient.mk_add, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    ZLattice.discriminantGroup_mk_eq_zero_iff]
  change Real.sqrt 2 • (α + β) - (Real.sqrt 2 • α + Real.sqrt 2 • β) ∈ gammaLattice X
  rw [smul_add, sub_self]; exact (gammaLattice X).zero_mem

private lemma mkDisc3_sub {m : ℕ} {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))}
    (hX : IsScaledHalfDesign m X) {α β : EuclideanSpace ℝ (Fin (paramN m))}
    {hα : α ∈ ZLattice.dual (designLattice X)} {hβ : β ∈ ZLattice.dual (designLattice X)} :
    mkDisc3 hX (Submodule.sub_mem _ hα hβ) = mkDisc3 hX hα - mkDisc3 hX hβ := by
  dsimp only [mkDisc3]
  rw [← Submodule.Quotient.mk_sub, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    ZLattice.discriminantGroup_mk_eq_zero_iff]
  change Real.sqrt 2 • (α - β) - (Real.sqrt 2 • α - Real.sqrt 2 • β) ∈ gammaLattice X
  rw [smul_sub, sub_self]; exact (gammaLattice X).zero_mem

private lemma mkDisc3_zsmul {m : ℕ} {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))}
    (hX : IsScaledHalfDesign m X) (k : ℤ) {α : EuclideanSpace ℝ (Fin (paramN m))}
    {hα : α ∈ ZLattice.dual (designLattice X)} :
    mkDisc3 hX (Submodule.smul_mem _ k hα) = k • mkDisc3 hX hα := by
  dsimp only [mkDisc3]
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    ZLattice.discriminantGroup_mk_eq_zero_iff]
  change Real.sqrt 2 • (k • α) - k • (Real.sqrt 2 • α) ∈ gammaLattice X
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_comm, sub_self]
  exact (gammaLattice X).zero_mem

private lemma zmod3_sq_eq_one_of_ne_zero {x : ZMod 3} (hx : x ≠ 0) : x ^ 2 = 1 := by
  fin_cases x <;> first | exact absurd rfl hx | rfl

private lemma prime_three : Nat.Prime 3 := by decide

private lemma factorization_three_eq {k : ℕ} (v : ℕ) :
    padicValNat 3 k = v ↔ k.factorization 3 = v := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ prime_three]

private lemma three_dvd_of_padicValNat_three_eq_one {k : ℕ} (hk : k ≠ 0)
    (hv : padicValNat 3 k = 1) : 3 ∣ k := by
  rw [factorization_three_eq] at hv
  exact (prime_three.pow_dvd_iff_le_factorization hk).mpr (by omega : 1 ≤ k.factorization 3)

private noncomputable def sylowSubgroupEquivPrimary {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (p : ℕ) : sylowSubgroup H p ≃+ AddCommGroup.primaryComponent H p where
  toFun x := ⟨⟨x.1, ((mem_sylowSubgroup_iff _ _ _).mp x.2).1⟩,
    ((mem_sylowSubgroup_iff _ _ _).mp x.2).2.imp fun _ ha ↦ Subtype.ext ha⟩
  invFun x := ⟨x.1.1, (mem_sylowSubgroup_iff _ _ _).mpr
    ⟨x.1.2, x.2.imp fun _ ha ↦ congrArg Subtype.val ha⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma padicValNat_three_six_mul {m : ℕ} (hm : 0 < m)
    (hval3 : padicValNat 3 (m * (m + 1)) = 1) : padicValNat 3 (6 * m * (m + 1)) = 2 := by
  rw [factorization_three_eq] at hval3 ⊢
  have h6 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
      prime_three.factorization_self, zero_add]
  rw [show 6 * m * (m + 1) = 6 * (m * (m + 1)) by ring,
    Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply, h6, hval3]

private lemma norm_sq_three_mul_int_of_mem_syl3 {m : ℕ} (hm : 0 < m)
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (hval3 : padicValNat 3 (m * (m + 1)) = 1)
    {α : EuclideanSpace ℝ (Fin (paramN m))} (hα : α ∈ ZLattice.dual (designLattice X))
    (hγ : mkDisc3 hX hα ∈ sylowSubgroup (middleSubgroup X) 3) :
    ∃ u : ℤ, ⟪α, α⟫ = (u : ℝ) / 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  obtain ⟨q, hq, ⟨e, he⟩, hbound⟩ :=
    norm_sq_rat_of_mem_sylowSubgroup_middleSubgroup hm hX prime_three hα hγ
  by_cases hq0 : q = 0
  · subst q; exact ⟨0, by simpa using hq.symm⟩
  · have hb0 := hbound hq0; rw [padicValNat_three_six_mul hm hval3] at hb0
    have he1 : e ≤ 1 := by
      by_contra he2
      have hval_div : padicValRat 3 q = padicValRat 3 (q.num : ℚ) - padicValRat 3 (q.den : ℚ) := by
        conv_lhs => rw [(Rat.num_div_den q).symm]
        exact padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq0))
          (Nat.cast_ne_zero.mpr q.den_nz)
      have hp_dvd_den : 3 ∣ q.den := he ▸ dvd_pow_self 3 (by omega)
      have hp_ndvd_num : ¬ 3 ∣ q.num.natAbs := fun hd ↦
        prime_three.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hd hp_dvd_den)
      have hnum_zero : padicValRat 3 (q.num : ℚ) = 0 := by
        rw [padicValRat.of_int, padicValInt, multiplicity_eq_zero_of_not_dvd hp_ndvd_num,
          Nat.cast_zero]
      have hden_val : padicValRat 3 (q.den : ℚ) = (e : ℤ) := by
        rw [he, padicValRat.of_nat, multiplicity_pow_self_of_prime prime_three.prime]
      omega
    obtain ⟨r, hr⟩ : q.den ∣ 3 := he ▸ pow_dvd_pow 3 he1
    refine ⟨q.num * (r : ℤ), ?_⟩; rw [← hq]
    have hr_cast : (3 : ℚ) = (q.den : ℚ) * (r : ℚ) := by exact_mod_cast hr
    have hq_eq : q = ((q.num * (r : ℤ) : ℤ) : ℚ) / 3 := by
      rw [eq_div_iff (by norm_num : (3 : ℚ) ≠ 0), hr_cast]
      calc q * ((q.den : ℚ) * (r : ℚ)) = (q * (q.den : ℚ)) * (r : ℚ) := by ring
        _ = ((q.num * (r : ℤ) : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
    exact_mod_cast hq_eq

private lemma exists_three_mul_coprime_of_val_one {m : ℕ} (hm : 0 < m)
    (hval3 : padicValNat 3 (m * (m + 1)) = 1) :
    ∃ M₀ : ℤ, (m * (m + 1) : ℤ) = 3 * M₀ ∧ ¬ (3 : ℤ) ∣ M₀ := by
  rw [factorization_three_eq] at hval3
  obtain ⟨k, hk⟩ := (prime_three.pow_dvd_iff_le_factorization
    (by positivity : m * (m + 1) ≠ 0)).mpr (by omega : 1 ≤ (m * (m + 1)).factorization 3)
  refine ⟨(k : ℤ), by exact_mod_cast (by simpa using hk : m * (m + 1) = 3 * k), fun hd ↦ ?_⟩
  obtain ⟨r, hr⟩ := Int.ofNat_dvd.mp hd
  have h9 : 3 ^ 2 ∣ m * (m + 1) := ⟨r, by rw [hk, hr]; ring⟩
  have hle := (prime_three.pow_dvd_iff_le_factorization (by positivity : m * (m + 1) ≠ 0)).mp h9
  omega

private lemma norm_sq_mod_zero_or_one_third_of_mem_syl3 {m : ℕ} (hm : 0 < m)
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (hmod3 : m % 3 = 0) (hval3 : padicValNat 3 (m * (m + 1)) = 1)
    {α : EuclideanSpace ℝ (Fin (paramN m))} (hα : α ∈ ZLattice.dual (designLattice X))
    (hγ : mkDisc3 hX hα ∈ sylowSubgroup (middleSubgroup X) 3) :
    (∃ k : ℤ, ⟪α, α⟫ = k) ∨ (∃ k : ℤ, ⟪α, α⟫ = (1 / 3 : ℝ) + k) := by
  obtain ⟨u, hu⟩ := norm_sq_three_mul_int_of_mem_syl3 hm hX hval3 hα hγ
  by_cases h3u : (3 : ℤ) ∣ u
  · obtain ⟨k, rfl⟩ := h3u; left; refine ⟨k, ?_⟩; rw [hu]; push_cast; ring
  · right; have hp3_fact : Fact (Nat.Prime 3) := ⟨prime_three⟩
    obtain ⟨J, hJ⟩ := twelve_dvd_quartic_norm_of_mem_dual hm hX hα; rw [hu] at hJ
    obtain ⟨M₀, hM₀, hM₀_ndvd⟩ := exists_three_mul_coprime_of_val_one hm hval3
    have hint_eq : M₀ * u * (u - (paramD m : ℤ)) = 3 * (4 * J) := by
      refine Int.cast_injective (α := ℝ) ?_
      have hM₀_r : ((m * (m + 1) : ℤ) : ℝ) = 3 * (M₀ : ℝ) := by exact_mod_cast hM₀
      have hJ' : ((m * (m + 1) : ℤ) : ℝ) * ((u : ℝ) * ((u : ℝ) - (paramD m : ℝ))) =
          3 * (12 * (J : ℝ)) := by push_cast; linear_combination 3 * hJ
      rw [hM₀_r] at hJ'; push_cast; linear_combination (1 / 3 : ℝ) * hJ'
    have hzmod : ((M₀ * u * (u - (paramD m : ℤ)) : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨4 * J, hint_eq⟩
    push_cast at hzmod
    have hM₀_ne : (M₀ : ZMod 3) ≠ 0 := fun h0 ↦
      hM₀_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0)
    have hu_ne : (u : ZMod 3) ≠ 0 := fun h0 ↦ h3u ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0)
    have hsub0 : (u : ZMod 3) - ((paramD m : ℤ) : ZMod 3) = 0 :=
      (mul_eq_zero.mp hzmod).resolve_left (mul_ne_zero hM₀_ne hu_ne)
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - (paramD m : ℤ)) 3).mp
      (by push_cast; exact hsub0)
    have hd_mod : (paramD m : ℤ) = 3 * (2 * (m / 3 : ℕ) : ℤ) + 1 := by rw [paramD_def]; omega
    refine ⟨q + 2 * (m / 3 : ℕ), ?_⟩
    have hu_eq : u = 3 * (q + 2 * (m / 3 : ℕ)) + 1 := by omega
    rw [hu, hu_eq]; push_cast; ring

/-- **Lemma 5.4 (i)** (`\label{lem:three-primary}`). When $m \equiv 0 \pmod{3}$ and
$\nu_3(m(m + 1)) = 1$, every nonzero class $\sqrt{2}\alpha + \Gamma$ in
$\mathrm{Syl}_3(\sqrt{2}\Lambda^*/\Gamma)$ satisfies $\langle\alpha,\alpha\rangle \in
\tfrac{1}{3} + \mathbb{Z}$. -/
theorem norm_sq_mod_one_of_mem_sylowSubgroup_three {m : ℕ} (hm : 0 < m)
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (hmod3 : m % 3 = 0) (hval3 : padicValNat 3 (m * (m + 1)) = 1)
    {α : EuclideanSpace ℝ (Fin (paramN m))} (hα : α ∈ ZLattice.dual (designLattice X))
    (hγ : (Submodule.Quotient.mk ⟨Real.sqrt 2 • α,
      (gammaLattice_le_sqrt_two_dual hX).2
        (Submodule.smul_mem_pointwise_smul α (Real.sqrt 2) _ hα)⟩ :
      ZLattice.DiscriminantGroup (gammaLattice X)) ∈ sylowSubgroup (middleSubgroup X) 3)
    (hγ0 : (Submodule.Quotient.mk ⟨Real.sqrt 2 • α,
      (gammaLattice_le_sqrt_two_dual hX).2
        (Submodule.smul_mem_pointwise_smul α (Real.sqrt 2) _ hα)⟩ :
      ZLattice.DiscriminantGroup (gammaLattice X)) ≠ 0) :
    ∃ k : ℤ, ⟪α, α⟫ = (1 / 3 : ℝ) + k := by
  have hp3_fact : Fact (Nat.Prime 3) := ⟨prime_three⟩
  change mkDisc3 hX hα ∈ sylowSubgroup (middleSubgroup X) 3 at hγ
  change mkDisc3 hX hα ≠ 0 at hγ0
  rcases norm_sq_mod_zero_or_one_third_of_mem_syl3 hm hX hmod3 hval3 hα hγ with ⟨t, ht⟩ | h13
  · exfalso
    obtain ⟨β, hβ, hβ_syl, hnot_int⟩ :=
      exists_not_int_two_mul_inner_of_mem_sylowSubgroup hm hX prime_three hα hγ hγ0
    change mkDisc3 hX hβ ∈ sylowSubgroup (middleSubgroup X) 3 at hβ_syl
    have hab_mem : α + β ∈ ZLattice.dual (designLattice X) :=
      (ZLattice.dual (designLattice X)).add_mem hα hβ
    have hab_syl : mkDisc3 hX hab_mem ∈ sylowSubgroup (middleSubgroup X) 3 := by
      rw [mkDisc3_add hX (hα := hα) (hβ := hβ)]
      exact (sylowSubgroup (middleSubgroup X) 3).add_mem hγ hβ_syl
    obtain ⟨b, hb⟩ := norm_sq_three_mul_int_of_mem_syl3 hm hX hval3 hβ hβ_syl
    obtain ⟨c, hc⟩ := norm_sq_three_mul_int_of_mem_syl3 hm hX hval3 hab_mem hab_syl
    let r : ℤ := c - 3 * t - b
    have h2ab : 2 * ⟪α, β⟫ = (r : ℝ) / 3 := by
      have hpol : ⟪α + β, α + β⟫ = ⟪α, α⟫ + 2 * ⟪α, β⟫ + ⟪β, β⟫ := by
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm β α]; ring
      rw [hc, ht, hb] at hpol; dsimp only [r]; push_cast; linarith
    have hr_ne : (r : ZMod 3) ≠ 0 := by
      intro h0; obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
      apply hnot_int; refine ⟨q, ?_⟩; rw [h2ab, hq]; push_cast; ring
    have hstep : ∀ k : ℤ, ((b + k * r : ℤ) : ZMod 3) ≠ 2 := by
      intro k hk2
      let w : EuclideanSpace ℝ (Fin (paramN m)) := β + k • α
      have hw : w ∈ ZLattice.dual (designLattice X) :=
        (ZLattice.dual (designLattice X)).add_mem hβ
          ((ZLattice.dual (designLattice X)).smul_mem k hα)
      have hw_syl : mkDisc3 hX hw ∈ sylowSubgroup (middleSubgroup X) 3 := by
        dsimp only [w]
        rw [mkDisc3_add hX (hα := hβ) (hβ := (ZLattice.dual (designLattice X)).smul_mem k hα),
          mkDisc3_zsmul hX k (hα := hα)]
        exact (sylowSubgroup (middleSubgroup X) 3).add_mem hβ_syl
          ((sylowSubgroup (middleSubgroup X) 3).zsmul_mem hγ k)
      have hw_norm : ⟪w, w⟫ = ((b + k * r : ℤ) : ℝ) / 3 + ((k ^ 2 * t : ℤ) : ℝ) := by
        calc ⟪w, w⟫
            = ⟪β, β⟫ + (k : ℝ) * ⟪α, β⟫ + (⟪α, β⟫ * (k : ℝ) + (k : ℝ) * ((k : ℝ) * ⟪α, α⟫)) := by
                dsimp only [w]
                rw [inner_add_left, inner_add_right, inner_add_right, ← Int.cast_smul_eq_zsmul ℝ]
                simp_rw [inner_smul_left, inner_smul_right, conj_trivial]
                rw [real_inner_comm α β]; ring
          _ = ⟪β, β⟫ + (k : ℝ) * (2 * ⟪α, β⟫) + (k : ℝ) ^ 2 * ⟪α, α⟫ := by ring
          _ = ((b + k * r : ℤ) : ℝ) / 3 + ((k ^ 2 * t : ℤ) : ℝ) := by
                rw [hb, ht, h2ab]; push_cast; ring
      rcases norm_sq_mod_zero_or_one_third_of_mem_syl3 hm hX hmod3 hval3 hw hw_syl with
        ⟨z, hz⟩ | ⟨z, hz⟩
      · have hint : b + k * r = 3 * (z - k ^ 2 * t) := by
          refine Int.cast_injective (α := ℝ) ?_
          push_cast at hw_norm ⊢; linear_combination 3 * hz - 3 * hw_norm
        have h0 : ((b + k * r : ℤ) : ZMod 3) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨z - k ^ 2 * t, hint⟩
        rw [h0] at hk2; cases hk2
      · have hint : b + k * r - 1 = 3 * (z - k ^ 2 * t) := by
          refine Int.cast_injective (α := ℝ) ?_
          push_cast at hw_norm ⊢; linear_combination 3 * hz - 3 * hw_norm
        have h1 : ((b + k * r - 1 : ℤ) : ZMod 3) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨z - k ^ 2 * t, hint⟩
        push_cast at h1 hk2
        have h2eq : (b : ZMod 3) + (k : ZMod 3) * (r : ZMod 3) = 1 := sub_eq_zero.mp h1
        rw [h2eq] at hk2; cases hk2
    have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2
    push_cast at h0 h1 h2; simp only [zero_mul, add_zero, one_mul] at h0 h1 h2
    generalize hb3 : (b : ZMod 3) = rb at h0 h1 h2
    generalize hr3 : (r : ZMod 3) = rr at hr_ne h1 h2
    fin_cases rb <;> fin_cases rr <;> contradiction
  · exact h13

/-- **Lemma 5.4 (ii)** (`\label{lem:three-primary}`). Under the assumptions of Lemma 5.4(i), if
$\mathrm{Syl}_3(\sqrt{2}\Lambda^*/\Gamma)$ is nontrivial, then
$|\mathrm{Syl}_3(\sqrt{2}\Lambda^*/\Gamma)| = 3$ and $\nu_3(\det \Lambda) = 1$. -/
theorem card_sylowSubgroup_three_eq_three_and_padicValNat_det_eq_one {m : ℕ} (hm : 0 < m)
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (hmod3 : m % 3 = 0) (hval3 : padicValNat 3 (m * (m + 1)) = 1)
    (hne : sylowSubgroup (middleSubgroup X) 3 ≠ ⊥) :
    Nat.card (sylowSubgroup (middleSubgroup X) 3) = 3 ∧
      padicValNat 3 (Nat.card (ZLattice.DiscriminantGroup (designLattice X))) = 1 := by
  classical
  have := discreteTopology_gammaLattice hX; have := isZLattice_gammaLattice hm hX
  have := (isEven_gammaLattice hX).isIntegral.finite_discriminantGroup
  have := discreteTopology_designLattice hX; have := isZLattice_designLattice hm hX
  have := (isIntegral_designLattice hX).finite_discriminantGroup
  have := finite_middleSubgroup hm hX
  let S₃ := sylowSubgroup (middleSubgroup X) 3
  have hS₃_fin : Finite S₃ := Finite.of_injective
    (fun x : S₃ ↦ (x : ZLattice.DiscriminantGroup (gammaLattice X))) Subtype.val_injective
  let _ := Fintype.ofFinite S₃
  obtain ⟨γ₁, hγ₁_mem, hγ₁_ne⟩ : ∃ γ₁ ∈ S₃, γ₁ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext x; exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ S₃.zero_mem⟩
  have hle3 : Nat.card S₃ ≤ 3 := by
    by_contra hgt; push Not at hgt
    have hgt' : 3 < Fintype.card S₃ := by rwa [← Nat.card_eq_fintype_card]
    let x₁ : S₃ := ⟨γ₁, hγ₁_mem⟩; let small : Finset S₃ := {0, x₁, -x₁}
    have hsmall_card : small.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hne_univ : small ≠ Finset.univ := fun h ↦ by
      have := congrArg Finset.card h; rw [Finset.card_univ] at this; omega
    obtain ⟨x₂, hx₂_not_mem⟩ := Finset.not_subset.mp fun hsub ↦
      hne_univ (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
    simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂_not_mem
    obtain ⟨_, hx₂_0, hx₂_1, hx₂_neg1⟩ := hx₂_not_mem
    have hsum_ne : x₁ + x₂ ≠ 0 := fun h ↦ hx₂_neg1 (eq_neg_of_add_eq_zero_right h)
    have hsub_ne : x₁ - x₂ ≠ 0 := fun h ↦ hx₂_1 (sub_eq_zero.mp h).symm
    obtain ⟨α, hα, hα_mk⟩ :=
      (mem_middleSubgroup_iff hX x₁.1).mp ((mem_sylowSubgroup_iff _ _ _).mp x₁.2).1
    obtain ⟨β, hβ, hβ_mk⟩ :=
      (mem_middleSubgroup_iff hX x₂.1).mp ((mem_sylowSubgroup_iff _ _ _).mp x₂.2).1
    change mkDisc3 hX hα = x₁.1 at hα_mk; change mkDisc3 hX hβ = x₂.1 at hβ_mk
    obtain ⟨k₁, hk₁⟩ := norm_sq_mod_one_of_mem_sylowSubgroup_three hm hX hmod3 hval3 hα
      (by change mkDisc3 hX hα ∈ _; rw [hα_mk]; exact x₁.2)
      (by change mkDisc3 hX hα ≠ 0; rw [hα_mk]; exact hγ₁_ne)
    obtain ⟨k₂, hk₂⟩ := norm_sq_mod_one_of_mem_sylowSubgroup_three hm hX hmod3 hval3 hβ
      (by change mkDisc3 hX hβ ∈ _; rw [hβ_mk]; exact x₂.2)
      (by change mkDisc3 hX hβ ≠ 0; rw [hβ_mk]; exact fun h0 ↦ hx₂_0 (Subtype.ext h0))
    have hab_mem : α + β ∈ ZLattice.dual (designLattice X) :=
      (ZLattice.dual (designLattice X)).add_mem hα hβ
    have hsub_mem : α - β ∈ ZLattice.dual (designLattice X) :=
      (ZLattice.dual (designLattice X)).sub_mem hα hβ
    have hab_mk : mkDisc3 hX hab_mem = (x₁ + x₂).1 := by
      rw [mkDisc3_add hX (hα := hα) (hβ := hβ), hα_mk, hβ_mk]; rfl
    have hsub_mk : mkDisc3 hX hsub_mem = (x₁ - x₂).1 := by
      rw [mkDisc3_sub hX (hα := hα) (hβ := hβ), hα_mk, hβ_mk]; rfl
    obtain ⟨k₃, hk₃⟩ := norm_sq_mod_one_of_mem_sylowSubgroup_three hm hX hmod3 hval3 hab_mem
      (by change mkDisc3 hX hab_mem ∈ _; rw [hab_mk]; exact (x₁ + x₂).2)
      (by change mkDisc3 hX hab_mem ≠ 0; rw [hab_mk]; exact fun h0 ↦ hsum_ne (Subtype.ext h0))
    obtain ⟨k₄, hk₄⟩ := norm_sq_mod_one_of_mem_sylowSubgroup_three hm hX hmod3 hval3 hsub_mem
      (by change mkDisc3 hX hsub_mem ∈ _; rw [hsub_mk]; exact (x₁ - x₂).2)
      (by change mkDisc3 hX hsub_mem ≠ 0; rw [hsub_mk]; exact fun h0 ↦ hsub_ne (Subtype.ext h0))
    have hpar : ⟪α + β, α + β⟫ + ⟪α - β, α - β⟫ = 2 * ⟪α, α⟫ + 2 * ⟪β, β⟫ := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_comm β α]; ring
    rw [hk₁, hk₂, hk₃, hk₄] at hpar
    have hint : 3 * (k₃ + k₄ - 2 * (k₁ + k₂)) = 2 :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  have hcard_pow : Nat.card S₃ = 3 ^ ((Nat.card (middleSubgroup X)).factorization 3) := by
    rw [Nat.card_congr (sylowSubgroupEquivPrimary (middleSubgroup X) 3).toEquiv,
      TauCeti.AddCommGroup.natCard_primaryComponent _ prime_three]
  have h1_lt : 1 < Nat.card S₃ := by
    have hnot_sub : ¬ Subsingleton S₃ := fun hsub ↦
      hγ₁_ne (congrArg Subtype.val (Subsingleton.elim (⟨γ₁, hγ₁_mem⟩ : S₃) 0))
    have hpos : 0 < Nat.card S₃ := Nat.card_pos
    have hne1 : Nat.card S₃ ≠ 1 := fun h1 ↦ hnot_sub (Nat.card_eq_one_iff_unique.mp h1).1
    omega
  have hfac_eq : (Nat.card (middleSubgroup X)).factorization 3 = 1 := by
    rw [hcard_pow] at h1_lt hle3
    have hge1 : 1 ≤ (Nat.card (middleSubgroup X)).factorization 3 := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at h1_lt
    have hle1 : (Nat.card (middleSubgroup X)).factorization 3 ≤ 1 := by
      by_contra h2
      have := pow_le_pow_right' (by omega : 1 ≤ 3)
        (by omega : 2 ≤ (Nat.card (middleSubgroup X)).factorization 3)
      omega
    omega
  refine ⟨by rw [hcard_pow, hfac_eq, pow_one], ?_⟩
  rw [factorization_three_eq, card_discriminantGroup_designLattice hm hX,
    Nat.factorization_mul (pow_ne_zero _ (by norm_num)) Nat.card_pos.ne',
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), smul_zero, zero_add, hfac_eq]

/-! ### 2. Lemma 5.5: Symmetric-Square Residue Constraint -/

private lemma card_and_prod_lt_pairs_fin (k : ℕ) (f : Fin k → ℤ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k * (k - 1) / 2 ∧
      (∏ p : {p : Fin k × Fin k // p.1 < p.2}, f p.1.1 * f p.1.2) =
        (∏ i : Fin k, f i) ^ (k - 1) := by
  rw [Fintype.card_subtype]
  induction k with
  | zero => simp
  | succ k ih =>
    let S := Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2)
    let S_init := S.filter (fun p ↦ p.2 ≠ Fin.last k)
    let S_last := S.filter (fun p ↦ p.2 = Fin.last k)
    have hunion : S_init ∪ S_last = S := by
      ext p; by_cases h : p.2 = Fin.last k <;> simp [S_init, S_last, h]
    have hdisj : Disjoint S_init S_last := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    let eInit : {p : Fin k × Fin k // p.1 < p.2} ≃ S_init :=
      { toFun := fun q ↦ ⟨(q.1.1.castSucc, q.1.2.castSucc), by
          simp only [S_init, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.castSucc_lt_castSucc_iff.mpr q.2, Fin.castSucc_ne_last q.1.2⟩⟩
        invFun := fun p ↦ ⟨(p.1.1.castPred (fun h ↦ by
            have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2
            rw [h] at hlt; exact not_lt_of_ge (Fin.le_last _) hlt),
          p.1.2.castPred (Finset.mem_filter.mp p.2).2),
          by simpa [Fin.castPred_lt_castPred_iff] using
            (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2⟩
        left_inv := fun q ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    let eLast : Fin k ≃ S_last :=
      { toFun := fun i ↦ ⟨(i.castSucc, Fin.last k), by
          simp only [S_last, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.castSucc_lt_last i, trivial⟩⟩
        invFun := fun p ↦ p.1.1.castPred (fun h ↦ by
          obtain ⟨hpS, hplast⟩ := Finset.mem_filter.mp p.2
          have hlt := (Finset.mem_filter.mp hpS).2; rw [h, hplast] at hlt; exact lt_irrefl _ hlt)
        left_inv := fun i ↦ by simp
        right_inv := fun p ↦ Subtype.ext (Prod.ext (by simp) (Finset.mem_filter.mp p.2).2.symm) }
    obtain ⟨ih_card, ih_prod⟩ := ih (fun i : Fin k ↦ f i.castSucc)
    have hinit_card : S_init.card = k * (k - 1) / 2 := by
      rw [← Fintype.card_coe, ← Fintype.card_congr eInit, Fintype.card_subtype]; exact ih_card
    have hlast_card : S_last.card = k := by
      rw [← Fintype.card_coe, ← Fintype.card_congr eLast, Fintype.card_fin]
    refine ⟨?_, ?_⟩
    · change S.card = (k + 1) * (k + 1 - 1) / 2
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hinit_card, hlast_card]
      cases k with | zero => simp | succ k =>
        rw [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega,
          show k + 2 - 1 = k + 1 by omega]
        have hmul : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by ring
        have hdiv := congrArg (· / 2) hmul; omega
    · change (∏ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2},
          (fun q : Fin (k + 1) × Fin (k + 1) ↦ f q.1 * f q.2) p.1) = _
      rw [← Finset.prod_subtype S (fun p ↦ by simp [S]) (fun p ↦ f p.1 * f p.2),
        ← hunion, Finset.prod_union hdisj]
      have hinit_prod : (∏ p ∈ S_init, f p.1 * f p.2) = (∏ i : Fin k, f i.castSucc) ^ (k - 1) := by
        rw [← Finset.prod_coe_sort S_init (fun p ↦ f p.1 * f p.2), ← eInit.prod_comp]; exact ih_prod
      have hlast_prod : (∏ p ∈ S_last, f p.1 * f p.2) =
          (∏ i : Fin k, f i.castSucc) * f (Fin.last k) ^ k := by
        rw [← Finset.prod_coe_sort S_last (fun p ↦ f p.1 * f p.2), ← eLast.prod_comp]
        have heq : ∀ i : Fin k, f (eLast i).1.1 * f (eLast i).1.2 =
            f i.castSucc * f (Fin.last k) := fun _ ↦ rfl
        simp_rw [heq]
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hinit_prod, hlast_prod, Fin.prod_univ_castSucc]
      cases k with | zero => simp | succ k =>
        have hk : (k + 1 - 1) + 1 = k + 1 := by omega
        calc (∏ i : Fin (k + 1), f i.castSucc) ^ (k + 1 - 1) *
              ((∏ i : Fin (k + 1), f i.castSucc) * f (Fin.last (k + 1)) ^ (k + 1))
            = (∏ i : Fin (k + 1), f i.castSucc) ^ ((k + 1 - 1) + 1) *
                f (Fin.last (k + 1)) ^ (k + 1) := by rw [pow_succ]; ring
          _ = ((∏ i : Fin (k + 1), f i.castSucc) * f (Fin.last (k + 1))) ^ (k + 1) := by
              rw [hk, mul_pow]

private lemma det_diag_add_allOnes {N : ℕ} (hN : 0 < N) (a : ℤ) :
    (a • (1 : Matrix (Fin N) (Fin N) ℤ) + Matrix.of (fun _ _ : Fin N ↦ (1 : ℤ))).det =
      a ^ (N - 1) * (a + (N : ℤ)) := by
  let e0 : Fin N := ⟨0, hN⟩
  have hnot0 : ∀ {i j : Fin N}, j < i → i ≠ e0 := fun {i j} hij h ↦ by
    have h0 : i.1 = 0 := congrArg Fin.val h; have hlt : j.1 < i.1 := hij; omega
  let L₁ : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j ↦ if i = e0 ∨ i = j then 1 else 0
  let U₂ : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = e0 then -1 else 0
  have hL₁_det : L₁.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ by
      have hij' : j < i := hij; simp [L₁, ne_of_gt hij', hnot0 hij'])]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L₁]
  have hU₂_det : U₂.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ by
      have hij' : j < i := hij; simp [U₂, ne_of_gt hij', hnot0 hij'])]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U₂]
  let M : Matrix (Fin N) (Fin N) ℤ :=
    a • (1 : Matrix (Fin N) (Fin N) ℤ) + Matrix.of (fun _ _ : Fin N ↦ (1 : ℤ))
  let P : Matrix (Fin N) (Fin N) ℤ := L₁ * M * U₂
  have hsum_u : ∀ (j : Fin N) (hj : j ≠ e0) (f : Fin N → ℤ),
      (∑ k : Fin N, f k * (if k = j then 1 else if k = e0 then -1 else 0)) = f j - f e0 := by
    intro j hj f
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ e0⟩)]
    simp only [↓reduceIte, hj.symm]
    have hrest : (∑ k ∈ (Finset.univ.erase j).erase e0,
        f k * (if k = j then (1 : ℤ) else if k = e0 then -1 else 0)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        obtain ⟨hk0, hkj⟩ := Finset.mem_erase.mp hk; simp [hk0, (Finset.mem_erase.mp hkj).1]
    rw [hrest, add_zero]; ring
  have hP_entry : ∀ i j : Fin N, P i j = if i = e0 then (if j = e0 then a + (N : ℤ) else 0)
      else (if j = e0 then 1 else if i = j then a else 0) := by
    intro i j
    have hLM : ∀ k : Fin N, (L₁ * M) i k = if i = e0 then a + (N : ℤ)
        else (if i = k then a + 1 else 1) := by
      intro k
      simp only [Matrix.mul_apply, L₁, M, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hi0 : i = e0
      · subst hi0; simp [Finset.sum_add_distrib, Finset.sum_const]
      · simp only [hi0, false_or, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        by_cases hik : i = k <;> simp [hik]
    simp only [P, Matrix.mul_apply, hLM, U₂, Matrix.of_apply]
    by_cases hj0 : j = e0
    · subst hj0; rw [Finset.sum_eq_single e0]
      · by_cases hi0 : i = e0 <;> simp [hi0]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ e0) h
    · rw [hsum_u j hj0]; by_cases hi0 : i = e0 <;> by_cases hij : i = j <;> simp [hi0, hj0, hij]
  have hP_tri : P.transpose.BlockTriangular id := fun i j hij ↦ by
    have hij' : j < i := hij; simp only [Matrix.transpose_apply]; rw [hP_entry]
    by_cases hj0 : j = e0 <;> simp [hj0, hnot0 hij', ne_of_lt hij']
  have hP_det : P.det = a ^ (N - 1) * (a + (N : ℤ)) := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hP_tri,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e0)]
    have h0 : P.transpose e0 e0 = a + (N : ℤ) := by simp [hP_entry]
    have hrest : (∏ i ∈ Finset.univ.erase e0, P.transpose i i) = a ^ (N - 1) := by
      rw [Finset.prod_congr (g := fun _ ↦ a) rfl (fun i hi ↦ by
          simp only [Matrix.transpose_apply]; rw [hP_entry]; simp [(Finset.mem_erase.mp hi).1]),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    rw [h0, hrest, mul_comm]
  exact (by simp [P, Matrix.det_mul, hL₁_det, hU₂_det] : P.det = M.det).symm.trans hP_det

private lemma inner_sum_orth {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n))
    (horth : ∀ i j : Fin n, i ≠ j → ⟪v i, v j⟫ = 0) (a b : Fin n → ℝ) :
    ⟪∑ i : Fin n, a i • v i, ∑ j : Fin n, b j • v j⟫ =
      ∑ i : Fin n, a i * b i * ⟪v i, v i⟫ := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i, ⟪a i • v i, b j • v j⟫) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_left, inner_smul_right, conj_trivial,
        horth i j (Finset.ne_of_mem_erase hj).symm, mul_zero, mul_zero]
  rw [hrest, add_zero, inner_smul_left, inner_smul_right, conj_trivial, mul_assoc]

private lemma sq_sum_fin_eq_diag_add_off {n : ℕ} (w : Fin n → ℝ) :
    (∑ i : Fin n, w i) ^ 2 = (∑ i : Fin n, w i ^ 2) +
      2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2}, w p.1.1 * w p.1.2 := by
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hsplit : ∀ i : Fin n, (∑ j : Fin n, w i * w j) =
      w i ^ 2 + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), w i * w j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), w i * w j) := by
    intro i; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have herase : Finset.univ.erase i = (Finset.univ.filter (fun j : Fin n ↦ i < j)) ∪
        (Finset.univ.filter (fun j : Fin n ↦ j < i)) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ⟨fun hji ↦ (lt_or_gt_of_ne hji).symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
    rw [herase, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), sq]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), w i * w j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), w i * w j := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hji : j < i <;> simp [hji, mul_comm]
  have hpair : (∑ p : {p : Fin n × Fin n // p.1 < p.2}, w p.1.1 * w p.1.2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), w i * w j := by
    change (∑ p : {p : Fin n × Fin n // p.1 < p.2}, (fun q : Fin n × Fin n ↦ w q.1 * w q.2) p.1) = _
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
      (fun p ↦ by simp) (fun p ↦ w p.1 * w p.2), Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_filter]
  rw [hswap, ← Finset.mul_sum, hpair]; ring

private lemma rankModThree_submatrix_rows_ge {t t' r : ℕ} (e : Fin t' ≃ Fin t)
    (C : Matrix (Fin t) (Fin r) ℤ) : rankModThree C ≤ rankModThree (C.submatrix e id) := by
  have hp3_fact : Fact (Nat.Prime 3) := ⟨prime_three⟩
  let M : Matrix (Fin t) (Fin r) (ZMod 3) := C.map (Int.cast : ℤ → ZMod 3)
  let M' : Matrix (Fin t') (Fin r) (ZMod 3) := (C.submatrix e id).map (Int.cast : ℤ → ZMod 3)
  let φ : (Fin t' → ZMod 3) ≃ₗ[ZMod 3] (Fin t → ZMod 3) :=
    LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) e.symm
  have hle : LinearMap.range M.mulVecLin ≤ (LinearMap.range M'.mulVecLin).map φ.toLinearMap := by
    rintro _ ⟨x, rfl⟩; refine ⟨M'.mulVec x, ⟨x, rfl⟩, ?_⟩
    ext i; simp [φ, M, M', Matrix.mulVec, dotProduct]
  calc rankModThree C = Module.finrank (ZMod 3) (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank (ZMod 3) ((LinearMap.range M'.mulVecLin).map φ.toLinearMap) :=
        Submodule.finrank_mono hle
    _ = Module.finrank (ZMod 3) (LinearMap.range M'.mulVecLin) := φ.finrank_map_eq _
    _ = rankModThree (C.submatrix e id) := rfl

private lemma linearIndependent_cols_submatrix_rows {t t' r s : ℕ} (e : Fin t' ≃ Fin t)
    (R : Matrix (Fin t) (Fin r) ℤ) (j : Fin s ↪ Fin r)
    (hj : LinearIndependent (ZMod 3) (fun i : Fin s ↦ (R.map (Int.cast : ℤ → ZMod 3)).col (j i))) :
    LinearIndependent (ZMod 3)
      (fun i : Fin s ↦ ((R.submatrix e id).map (Int.cast : ℤ → ZMod 3)).col (j i)) := by
  have hp3_fact : Fact (Nat.Prime 3) := ⟨prime_three⟩
  let eFun : (Fin t → ZMod 3) ≃ₗ[ZMod 3] (Fin t' → ZMod 3) :=
    LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) e
  have heq : (fun i : Fin s ↦ ((R.submatrix e id).map (Int.cast : ℤ → ZMod 3)).col (j i)) =
      eFun ∘ (fun i : Fin s ↦ (R.map (Int.cast : ℤ → ZMod 3)).col (j i)) := by ext i k; rfl
  rw [heq]; exact (eFun.linearIndependent_iff (LinearEquiv.ker eFun)).mpr hj

private lemma det_diag_modThree_eq_one_of_gram_allOnes {s r : ℕ} (hs2 : 2 ≤ s) (hs_odd : Odd s)
    (d : Fin (2 * s - 1) → ℤ) (hd_unit : IsUnit ((∏ i, d i : ℤ) : ZMod 3))
    (R : Matrix (Fin (2 * s - 1)) (Fin r) ℤ)
    (hR_pair : ∀ r₁ r₂ : Fin r, ((R.transpose * Matrix.diagonal d * R) r₁ r₂ : ZMod 3) = 1)
    (j : Fin s ↪ Fin r)
    (hj_lin : LinearIndependent (ZMod 3)
      (fun i : Fin s ↦ (R.map (Int.cast : ℤ → ZMod 3)).col (j i))) :
    ((∏ i, d i : ℤ) : ZMod 3) = 1 := by
  let D₀ : Matrix (Fin (2 * s - 1)) (Fin (2 * s - 1)) (ZMod 3) := (Matrix.diagonal d).map Int.cast
  have hD₀_symm : D₀.IsSymm := by
    ext a b; simp only [D₀, Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  have hD₀_det : D₀.det = ((∏ i, d i : ℤ) : ZMod 3) := by simp [D₀, Matrix.det_diagonal]
  let z : Fin s → (Fin (2 * s - 1) → ZMod 3) := fun i ↦ (R.map (Int.cast : ℤ → ZMod 3)).col (j i)
  have hz_pair : ∀ i₁ i₂ : Fin s, dotProduct (z i₁) (D₀.mulVec (z i₂)) = 1 := by
    intro i₁ i₂
    have hdot : dotProduct (z i₁) (D₀.mulVec (z i₂)) =
        ((R.transpose * Matrix.diagonal d * R) (j i₁) (j i₂) : ZMod 3) := by
      simp only [dotProduct, Matrix.mulVec, z, D₀, Matrix.map_apply, Matrix.col,
        Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply, Int.cast_sum,
        Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp [mul_assoc]
      · intro b _ hba; simp [hba.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hdot, hR_pair]
  obtain ⟨a, ha0, ha_det⟩ :=
    exists_det_eq_neg_one_pow_mul_sq hs2 D₀ hD₀_symm (by rwa [hD₀_det]) z hj_lin hz_pair
  have ha_sq : a ^ 2 = 1 := zmod3_sq_eq_one_of_ne_zero ha0
  obtain ⟨k, rfl⟩ := hs_odd; have heven : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
  rw [← hD₀_det, ha_det, heven.neg_one_pow, one_mul, ha_sq]

/-- **Lemma 5.5** (`\label{lem:symmetric-square-residue}`, eqs. (5.5)–(5.14)).
If $\nu_3(m(m + 1)) = 1$ and $\bm v_0, \ldots, \bm v_{n - 1}$ is an orthogonal basis of
$\mathbb{R}^n$ with squared norms $3u_0, u_1, \ldots, u_{n - 1}$ ($3 \nmid u_j$) such that
$h \bm x \in \bigoplus_j \mathbb{Z}\bm v_j$ for all $\bm x \in X$ for some $h > 0$ with
$3 \nmid h$, then $\prod_{j \ne 0} u_j \equiv -1 \pmod{3}$. -/
theorem prod_tail_units_modEq_neg_one {m : ℕ} (hm : 0 < m) [NeZero (paramN m)]
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (hval3 : padicValNat 3 (m * (m + 1)) = 1)
    (v : Basis (Fin (paramN m)) ℝ (EuclideanSpace ℝ (Fin (paramN m))))
    (horth : ∀ i j : Fin (paramN m), i ≠ j → ⟪v i, v j⟫ = 0)
    (u : Fin (paramN m) → ℤ) (hu3 : ∀ j : Fin (paramN m), ¬ (3 : ℤ) ∣ u j)
    (hv0 : ⟪v 0, v 0⟫ = 3 * (u 0 : ℝ))
    (hvj : ∀ j : Fin (paramN m), j ≠ 0 → ⟪v j, v j⟫ = (u j : ℝ))
    (h : ℕ) (hh_pos : 0 < h) (hh3 : ¬ 3 ∣ h)
    (hspan : ∀ x ∈ X, ∃ c : Fin (paramN m) → ℤ, (h : ℝ) • x = ∑ j, (c j : ℝ) • v j) :
    (∏ j ∈ Finset.univ.erase 0, u j) ≡ -1 [ZMOD 3] := by
  classical
  have hp3 : Nat.Prime 3 := prime_three
  let n := paramN m; let N := n * (n + 1) / 2
  have hn7 : 7 ≤ n := seven_le_paramN hm; have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hn1_eq : n + 1 = 4 * m * (m + 1) := paramN_add_one hm
  have hn_mod8 : n % 8 = 7 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
    have hn1_8 : n + 1 = 8 * k := by linarith [show 4 * m * (m + 1) = 4 * (m * (m + 1)) by ring]
    omega
  let q := n / 8; have hnq : n = 8 * q + 7 := by omega
  have hN_val : N = (8 * q + 7) * (4 * q + 4) := by
    have hprod : n * (n + 1) = 2 * ((8 * q + 7) * (4 * q + 4)) := by rw [hnq]; ring
    dsimp only [N]; rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
  have hN_sub_n : N - n = (8 * q + 7) * (4 * q + 3) := by
    have : (8 * q + 7) * (4 * q + 4) = (8 * q + 7) * (4 * q + 3) + (8 * q + 7) := by ring
    omega
  have hN_sub_mod4 : (N - n) % 4 = 1 := by
    have : (8 * q + 7) * (4 * q + 3) = 4 * (8 * q ^ 2 + 13 * q + 5) + 1 := by ring
    omega
  let s := (N - n + 1) / 2; have hs_odd : Odd s := ⟨(N - n) / 4, by omega⟩
  have h21 : 21 ≤ (8 * q + 7) * (4 * q + 3) := by nlinarith
  have hs2 : 2 ≤ s := by omega
  have hN_sub_eq : N - n = 2 * s - 1 := by omega
  have hN_eq : (N - n) + n = N := by omega
  let tailIdx : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
  have htailIdx_ne0 : ∀ i : Fin (n - 1), tailIdx i ≠ 0 := fun i h0 ↦ by
    have := congrArg Fin.val h0; simp [tailIdx] at this
  have htailIdx_inj : Function.Injective tailIdx := fun a b hab ↦ Fin.ext (by
    have := congrArg Fin.val hab; simp [tailIdx] at this; omega)
  let Pairs := {p : Fin (n - 1) × Fin (n - 1) // p.1 < p.2}
  let Idx₀ := Fin (n - 1) ⊕ Pairs; let Idx₁ := Unit ⊕ Fin (n - 1)
  let uTail : Fin (n - 1) → ℤ := fun i ↦ u (tailIdx i)
  obtain ⟨hPairs_card, hPairs_prod⟩ := card_and_prod_lt_pairs_fin (n - 1) uTail
  have hIdx₀_card : Fintype.card Idx₀ = N - n := by
    have hpair_val : (n - 1) * (n - 1 - 1) / 2 = (4 * q + 3) * (8 * q + 5) := by
      have hprod : (n - 1) * (n - 1 - 1) = 2 * ((4 * q + 3) * (8 * q + 5)) := by
        rw [show n - 1 = 8 * q + 6 by omega, show 8 * q + 6 - 1 = 8 * q + 5 by omega]; ring
      rw [hprod, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [Fintype.card_sum, Fintype.card_fin, hPairs_card, hpair_val, hN_sub_n,
      show n - 1 = 8 * q + 6 by omega]; ring
  have hIdx₁_card : Fintype.card Idx₁ = n := by
    rw [Fintype.card_sum, Fintype.card_unit]; simp; omega
  let d₀ : Idx₀ → ℤ := fun α ↦ match α with
    | Sum.inl i => uTail i ^ 2 | Sum.inr p => 2 * uTail p.1.1 * uTail p.1.2
  let d₁ : Idx₁ → ℤ := fun β ↦ match β with
    | Sum.inl _ => 9 * u 0 ^ 2 | Sum.inr i => 6 * u 0 * uTail i
  let dAll : Idx₀ ⊕ Idx₁ → ℤ := Sum.elim d₀ d₁; let Ptail : ℤ := ∏ i : Fin (n - 1), uTail i
  have hPtail_eq : Ptail = ∏ j ∈ Finset.univ.erase 0, u j := by
    refine Finset.prod_bij (fun i _ ↦ tailIdx i)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨htailIdx_ne0 i, Finset.mem_univ _⟩)
      (fun a _ b _ hab ↦ htailIdx_inj hab) ?_ (fun _ _ ↦ rfl)
    intro j hj
    have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [tailIdx]; omega)⟩
  have hd₀_prod : (∏ α : Idx₀, d₀ α) = (2 : ℤ) ^ ((n - 1) * (n - 2) / 2) * Ptail ^ n := by
    rw [Fintype.prod_sum_type]
    have h1 : (∏ i : Fin (n - 1), d₀ (Sum.inl i)) = Ptail ^ 2 := by
      simp [d₀, Ptail, Finset.prod_pow]
    have h2 : (∏ p : Pairs, d₀ (Sum.inr p)) =
        (2 : ℤ) ^ ((n - 1) * (n - 2) / 2) * Ptail ^ (n - 2) := by
      have hterm : ∀ p : Pairs, d₀ (Sum.inr p) = 2 * (uTail p.1.1 * uTail p.1.2) := fun p ↦ by
        simp [d₀, mul_assoc]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hPairs_card, hPairs_prod,
        show n - 1 - 1 = n - 2 by omega]
    rw [h1, h2, show Ptail ^ 2 * ((2 : ℤ) ^ ((n - 1) * (n - 2) / 2) * Ptail ^ (n - 2)) =
      (2 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (Ptail ^ 2 * Ptail ^ (n - 2)) by ring, ← pow_add,
      show 2 + (n - 2) = n by omega]
  have hd₀_ndvd3 : ¬ (3 : ℤ) ∣ ∏ α : Idx₀, d₀ α := by
    rw [hd₀_prod]; have hp3' : Prime (3 : ℤ) := Int.prime_three
    have hP_ndvd : ¬ (3 : ℤ) ∣ Ptail := by
      rw [hPtail_eq]; intro hd
      obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd hp3' hd; exact hu3 j hj
    intro hd; rcases hp3'.dvd_or_dvd hd with h2 | hP
    · exact (by decide : ¬ (3 : ℤ) ∣ 2) (hp3'.dvd_of_dvd_pow h2)
    · exact hP_ndvd (hp3'.dvd_of_dvd_pow hP)
  have hd₁_prod : (∏ β : Idx₁, d₁ β) =
      (3 : ℤ) ^ (n + 1) * ((2 : ℤ) ^ (n - 1) * u 0 ^ (n + 1) * Ptail) := by
    rw [Fintype.prod_sum_type]
    have h1 : (∏ x : Unit, d₁ (Sum.inl x)) = 9 * u 0 ^ 2 := by simp [d₁]
    have h2 : (∏ i : Fin (n - 1), d₁ (Sum.inr i)) =
        (3 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (n - 1) * u 0 ^ (n - 1) * Ptail := by
      have hterm : ∀ i : Fin (n - 1), d₁ (Sum.inr i) = 3 * 2 * u 0 * uTail i := fun i ↦ by
        dsimp only [d₁]; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]; rfl
    rw [h1, h2, show (9 * u 0 ^ 2) *
      ((3 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (n - 1) * u 0 ^ (n - 1) * Ptail) =
      ((3 : ℤ) ^ 2 * (3 : ℤ) ^ (n - 1)) *
        ((2 : ℤ) ^ (n - 1) * (u 0 ^ 2 * u 0 ^ (n - 1)) * Ptail) by ring,
      ← pow_add, ← pow_add, show 2 + (n - 1) = n + 1 by omega]
  let eFin : Unit ⊕ Fin (n - 1) ≃ Fin n :=
    { toFun := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr i => tailIdx i
      invFun := fun j ↦ if hj : j = 0 then Sum.inl () else
        Sum.inr ⟨j.1 - 1, by have := j.2; have : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0); omega⟩
      left_inv := fun x ↦ by rcases x with _ | i <;> simp [htailIdx_ne0, tailIdx]
      right_inv := fun j ↦ by
        by_cases hj : j = 0
        · simp [hj]
        · have : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          simp only [hj, ↓reduceDIte]; ext; simp [tailIdx]; omega }
  let ePairs : Fin (n - 1) ⊕ Pairs ≃ {p : Fin n × Fin n // p.1 < p.2} :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => ⟨(0, tailIdx i), Nat.zero_lt_succ i.1⟩
        | Sum.inr p => ⟨(tailIdx p.1.1, tailIdx p.1.2), Nat.succ_lt_succ p.2⟩
      invFun := fun p ↦ if hp0 : p.1.1 = 0 then
        Sum.inl ⟨p.1.2.1 - 1, by have hlt := p.2; rw [hp0] at hlt; have := p.1.2.2; omega⟩
      else
        have hp1 : 0 < p.1.1.1 := Nat.pos_of_ne_zero fun h0 ↦ hp0 (Fin.ext h0)
        have hp2 : 0 < p.1.2.1 := lt_trans hp1 p.2
        Sum.inr ⟨(⟨p.1.1.1 - 1, by omega⟩, ⟨p.1.2.1 - 1, by omega⟩),
          Nat.sub_lt_sub_right (by omega) p.2⟩
      left_inv := fun x ↦ by rcases x with i | p <;> simp [htailIdx_ne0, tailIdx]
      right_inv := fun p ↦ by
        by_cases hp0 : p.1.1 = 0
        · have hlt := p.2; rw [hp0] at hlt; simp only [hp0, ↓reduceDIte]
          ext <;> simp [hp0, tailIdx]; omega
        · have hp1 : 0 < p.1.1.1 := Nat.pos_of_ne_zero fun h0 ↦ hp0 (Fin.ext h0)
          have hp2 : 0 < p.1.2.1 := lt_trans hp1 p.2
          simp only [hp0, ↓reduceDIte]; ext <;> simp [tailIdx] <;> omega }
  let eX : Fin N ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX.1])).symm
  choose c hc using fun r : Fin N ↦ hspan (eX r).1 (eX r).2
  let coeff : (Fin n → ℤ) → Idx₀ ⊕ Idx₁ → ℤ := fun a γ ↦ match γ with
    | Sum.inl (Sum.inl i) => a (tailIdx i) ^ 2
    | Sum.inl (Sum.inr p) => a (tailIdx p.1.1) * a (tailIdx p.1.2)
    | Sum.inr (Sum.inl _) => a 0 ^ 2
    | Sum.inr (Sum.inr i) => a 0 * a (tailIdx i)
  have hgram_id : ∀ a b : Fin n → ℤ,
      (∑ γ : Idx₀ ⊕ Idx₁, (coeff a γ : ℝ) * (dAll γ : ℝ) * (coeff b γ : ℝ)) =
        ⟪∑ j : Fin n, (a j : ℝ) • v j, ∑ j : Fin n, (b j : ℝ) • v j⟫ ^ 2 := by
    intro a b
    rw [inner_sum_orth v horth, sq_sum_fin_eq_diag_add_off]
    let w : Fin n → ℝ := fun j ↦ (a j : ℝ) * (b j : ℝ) * ⟪v j, v j⟫
    have hw0 : w 0 = 3 * (a 0 : ℝ) * (b 0 : ℝ) * (u 0 : ℝ) := by dsimp only [w]; rw [hv0]; ring
    have hw_tail : ∀ i : Fin (n - 1), w (tailIdx i) =
        (a (tailIdx i) : ℝ) * (b (tailIdx i) : ℝ) * (uTail i : ℝ) := fun i ↦ by
      dsimp only [w, uTail]; rw [hvj _ (htailIdx_ne0 i)]
    have hdiag : (∑ j : Fin n, w j ^ 2) =
        (coeff a (Sum.inr (Sum.inl ())) : ℝ) * (dAll (Sum.inr (Sum.inl ())) : ℝ) *
          (coeff b (Sum.inr (Sum.inl ())) : ℝ) +
        ∑ i : Fin (n - 1), (coeff a (Sum.inl (Sum.inl i)) : ℝ) *
          (dAll (Sum.inl (Sum.inl i)) : ℝ) * (coeff b (Sum.inl (Sum.inl i)) : ℝ) := by
      rw [← eFin.sum_comp, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
      simp only [eFin, Equiv.coe_fn_mk, hw0, hw_tail, coeff, dAll, d₁, d₀, Sum.elim_inl,
        Sum.elim_inr]
      push_cast; refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hoff : 2 * (∑ p : {p : Fin n × Fin n // p.1 < p.2}, w p.1.1 * w p.1.2) =
        (∑ i : Fin (n - 1), (coeff a (Sum.inr (Sum.inr i)) : ℝ) *
          (dAll (Sum.inr (Sum.inr i)) : ℝ) * (coeff b (Sum.inr (Sum.inr i)) : ℝ)) +
        (∑ p : Pairs, (coeff a (Sum.inl (Sum.inr p)) : ℝ) *
          (dAll (Sum.inl (Sum.inr p)) : ℝ) * (coeff b (Sum.inl (Sum.inr p)) : ℝ)) := by
      rw [← ePairs.sum_comp, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [ePairs, Equiv.coe_fn_mk, hw0, hw_tail, coeff, dAll, d₁, d₀, Sum.elim_inl,
        Sum.elim_inr]
      push_cast
      refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hunit : (∑ x : Unit, (coeff a (Sum.inr (Sum.inl x)) : ℝ) *
        (dAll (Sum.inr (Sum.inl x)) : ℝ) * (coeff b (Sum.inr (Sum.inl x)) : ℝ)) =
        (coeff a (Sum.inr (Sum.inl ())) : ℝ) * (dAll (Sum.inr (Sum.inl ())) : ℝ) *
          (coeff b (Sum.inr (Sum.inl ())) : ℝ) := by simp
    rw [hdiag, hoff, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, hunit]
    ring
  let eRow : Fin ((N - n) + n) ≃ Idx₀ ⊕ Idx₁ :=
    finSumFinEquiv.symm.trans ((Fintype.equivFinOfCardEq hIdx₀_card).symm.sumCongr
      (Fintype.equivFinOfCardEq hIdx₁_card).symm)
  let eAll : Fin N ≃ Idx₀ ⊕ Idx₁ := (finCongr hN_eq.symm).trans eRow
  let D : Matrix (Fin N) (Fin N) ℤ := Matrix.diagonal (dAll ∘ eAll)
  let C : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun γ r ↦ coeff (c r) (eAll γ)
  let J : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun _ _ ↦ 1
  have hCDC : C.transpose * D * C = (h : ℤ) ^ 4 • ((n + 1 : ℤ) • 1 + J) := by
    ext r₁ r₂
    refine Int.cast_injective (α := ℝ) ?_
    have hsum_eq : (((C.transpose * D * C) r₁ r₂ : ℤ) : ℝ) =
        ∑ γ : Idx₀ ⊕ Idx₁, (coeff (c r₁) γ : ℝ) * (dAll γ : ℝ) * (coeff (c r₂) γ : ℝ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.diagonal_apply, C,
        Matrix.of_apply]
      rw [← eAll.sum_comp]; push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp [mul_assoc]
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum_eq, hgram_id, ← hc r₁, ← hc r₂, inner_smul_left, inner_smul_right, conj_trivial]
    have hpow4 : ((h : ℝ) * ((h : ℝ) * ⟪(eX r₁).1, (eX r₂).1⟫)) ^ 2 =
        (h : ℝ) ^ 4 * ⟪(eX r₁).1, (eX r₂).1⟫ ^ 2 := by ring
    rw [hpow4]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, J, Matrix.of_apply,
      smul_eq_mul]
    by_cases hr : r₁ = r₂
    · subst hr
      rw [hX.2.1 (eX r₁).1 (eX r₁).2]
      have hn2 : (paramD m : ℝ) ^ 2 = (n : ℝ) + 2 := by
        have := congrArg (Nat.cast (R := ℝ)) (paramN_add_two hm)
        push_cast at this; dsimp only [n]; linarith
      rw [hn2]; simp only [↓reduceIte]; push_cast; ring
    · have hneX : (eX r₁).1 ≠ (eX r₂).1 := fun h0 ↦ hr (eX.injective (Subtype.ext h0))
      have hsq1 : ⟪(eX r₁).1, (eX r₂).1⟫ ^ 2 = 1 := by
        rcases hX.2.2.1 (eX r₁).1 (eX r₁).2 (eX r₂).1 (eX r₂).2 hneX with h1 | hm1 <;> simp [*]
      rw [hsq1]; simp only [hr, ↓reduceIte]; push_cast; ring
  have hD_det : D.det = (∏ α : Idx₀, d₀ α) * (∏ β : Idx₁, d₁ β) := by
    simp only [D, Matrix.det_diagonal, Function.comp_apply]
    rw [eAll.prod_comp, Fintype.prod_sum_type]; rfl
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hu3 0 ⟨0, by simp [h0]⟩
  have hP_ne : Ptail ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦
    hu3 (tailIdx i) ⟨0, by dsimp [uTail] at h0; simp [h0]⟩
  have hD_det_ne : D.det ≠ 0 := by
    rw [hD_det, hd₁_prod]; exact mul_ne_zero (fun h0 ↦ hd₀_ndvd3 ⟨0, by simp [h0]⟩) (by positivity)
  have hD_val : padicValNat 3 D.det.natAbs = n + 1 := by
    rw [hD_det, hd₁_prod, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    have hndvd_rem : ¬ 3 ∣ ((∏ α : Idx₀, d₀ α).natAbs *
        ((2 : ℤ) ^ (n - 1) * u 0 ^ (n + 1) * Ptail).natAbs) := by
      intro hd; rcases hp3.dvd_mul.mp hd with h1 | h2
      · exact hd₀_ndvd3 (Int.natCast_dvd.mpr h1)
      · have hp3' : Prime (3 : ℤ) := Int.prime_three
        rcases hp3'.dvd_or_dvd (Int.natCast_dvd.mpr h2) with h12 | hP
        · rcases hp3'.dvd_or_dvd h12 with h2p | hu0p
          · exact (by decide : ¬ (3 : ℤ) ∣ 2) (hp3'.dvd_of_dvd_pow h2p)
          · exact hu3 0 (hp3'.dvd_of_dvd_pow hu0p)
        · rw [hPtail_eq] at hP
          obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd hp3' hP; exact hu3 j hj
    have hpos1 : 0 < (∏ α : Idx₀, d₀ α).natAbs :=
      Int.natAbs_pos.mpr fun h0 ↦ hd₀_ndvd3 ⟨0, by simp [h0]⟩
    have hpos2 : 0 < ((2 : ℤ) ^ (n - 1) * u 0 ^ (n + 1) * Ptail).natAbs :=
      Int.natAbs_pos.mpr (by positivity)
    change padicValNat 3 ((∏ α : Idx₀, d₀ α).natAbs *
      (3 ^ (n + 1) * ((2 : ℤ) ^ (n - 1) * u 0 ^ (n + 1) * Ptail).natAbs)) = n + 1
    rw [factorization_three_eq,
      show (∏ α : Idx₀, d₀ α).natAbs *
          (3 ^ (n + 1) * ((2 : ℤ) ^ (n - 1) * u 0 ^ (n + 1) * Ptail).natAbs) =
        3 ^ (n + 1) * ((∏ α : Idx₀, d₀ α).natAbs *
          ((2 : ℤ) ^ (n - 1) * u 0 ^ (n + 1) * Ptail).natAbs) by ring,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, hp3.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hndvd_rem]; simp
  have hdet_eq := congrArg Matrix.det hCDC
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
    det_diag_add_allOnes (by omega : 0 < N) (n + 1 : ℤ)] at hdet_eq
  have hC_det_ne : C.det ≠ 0 := by
    intro hC0; rw [hC0] at hdet_eq
    have : (0 : ℤ) < ((h : ℤ) ^ 4) ^ N * ((n + 1 : ℤ) ^ (N - 1) * ((n + 1 : ℤ) + (N : ℤ))) := by
      positivity
    linarith
  have hn1_pos : 0 < n + 1 := by omega
  have hn1N_pos : 0 < n + 1 + N := by omega
  have hval_n1 : padicValNat 3 (n + 1) = 1 := by
    rw [hn1_eq, factorization_three_eq]; rw [factorization_three_eq] at hval3
    rw [show 4 * m * (m + 1) = 4 * (m * (m + 1)) by ring,
      Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4), zero_add, hval3]
  have hval_n1N : padicValNat 3 (n + 1 + N) = 1 := by
    have h2eq : 2 * (n + 1 + N) = (n + 1) * (paramD m ^ 2) := by
      have hd2 := paramN_add_two hm
      have hN2 : 2 * N = n * (n + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
      calc 2 * (n + 1 + N) = 2 * (n + 1) + 2 * N := by ring
        _ = 2 * (n + 1) + n * (n + 1) := by rw [hN2]
        _ = (n + 1) * (n + 2) := by ring
        _ = (n + 1) * (paramD m ^ 2) := by dsimp only [n] at hd2 ⊢; rw [hd2]
    have hd_ndvd3 : ¬ 3 ∣ paramD m := by
      rw [paramD_def]
      have h3m := three_dvd_of_padicValNat_three_eq_one (by positivity : m * (m + 1) ≠ 0) hval3
      rcases hp3.dvd_mul.mp h3m with h1 | h2 <;> omega
    rw [factorization_three_eq] at hval_n1 ⊢
    have hmul2 := congrArg (fun x : ℕ ↦ x.factorization 3) h2eq
    rw [Nat.factorization_mul (by norm_num) hn1N_pos.ne',
      Nat.factorization_mul hn1_pos.ne' (by rw [paramD_def]; positivity : paramD m ^ 2 ≠ 0),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add,
      Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd hd_ndvd3, smul_zero, add_zero, hval_n1] at hmul2
    exact hmul2
  have hC_val : padicValNat 3 C.det.natAbs = s - 1 := by
    have habs := congrArg Int.natAbs hdet_eq
    have hrhs : (((h : ℤ) ^ 4) ^ N * ((n + 1 : ℤ) ^ (N - 1) * ((n + 1 : ℤ) + (N : ℤ)))).natAbs =
        h ^ (4 * N) * ((n + 1) ^ (N - 1) * (n + 1 + N)) := by
      have : ((h : ℤ) ^ 4) ^ N * ((n + 1 : ℤ) ^ (N - 1) * ((n + 1 : ℤ) + (N : ℤ))) =
          ((h ^ (4 * N) * ((n + 1) ^ (N - 1) * (n + 1 + N)) : ℕ) : ℤ) := by
        push_cast; rw [← pow_mul]
      rw [this, Int.natAbs_natCast]
    have hlhs : (C.det * D.det * C.det).natAbs = C.det.natAbs ^ 2 * D.det.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; ring
    rw [hlhs, hrhs] at habs
    have hfac := congrArg (fun x : ℕ ↦ x.factorization 3) habs
    rw [Nat.factorization_mul (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hC_det_ne))
        (Int.natAbs_ne_zero.mpr hD_det_ne),
      Nat.factorization_mul (pow_ne_zero _ hh_pos.ne') (by positivity),
      Nat.factorization_mul (pow_ne_zero _ hn1_pos.ne') hn1N_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd hh3, smul_zero, zero_add] at hfac
    rw [factorization_three_eq] at hD_val hval_n1 hval_n1N ⊢
    rw [hD_val, hval_n1, hval_n1N] at hfac; simp only [smul_eq_mul, mul_one] at hfac; omega
  let C_blk : Matrix (Fin ((N - n) + n)) (Fin N) ℤ := C.submatrix (finCongr hN_eq) id
  let R : Matrix (Fin (N - n)) (Fin N) ℤ := C_blk.submatrix (Fin.castAdd n) id
  have hR_rank : s ≤ rankModThree R := by
    have h1 := sub_padicValNat_det_le_rankModThree C hC_det_ne
    have h2 : rankModThree C ≤ rankModThree C_blk :=
      rankModThree_submatrix_rows_ge (finCongr hN_eq) C
    have h3 : rankModThree C_blk ≤ rankModThree R + n := rankModThree_subRows_ge C_blk
    rw [hC_val] at h1; omega
  obtain ⟨j₀, hj₀_lin⟩ := (rankModThree_eq_greatest_linearIndependent_cols R).1
  let j : Fin s ↪ Fin N := ⟨fun i ↦ j₀ ⟨i.1, by omega⟩, fun a b hab ↦ Fin.ext (by
    have hval := congrArg Fin.val (j₀.injective hab); simp at hval; omega)⟩
  have hj_lin :
      LinearIndependent (ZMod 3) (fun i : Fin s ↦ (R.map (Int.cast : ℤ → ZMod 3)).col (j i)) :=
    hj₀_lin.comp (fun i : Fin s ↦ ⟨i.1, by omega⟩) (fun a b hab ↦ Fin.ext (by
      have hval := congrArg Fin.val hab; simp at hval; omega))
  let eIdx₀ : Fin (2 * s - 1) ≃ Idx₀ :=
    (finCongr hN_sub_eq.symm).trans (Fintype.equivFinOfCardEq hIdx₀_card).symm
  let d₀Fin : Fin (2 * s - 1) → ℤ := d₀ ∘ eIdx₀
  let R' : Matrix (Fin (2 * s - 1)) (Fin N) ℤ := R.submatrix (finCongr hN_sub_eq.symm) id
  have hd₀Fin_prod : (∏ k : Fin (2 * s - 1), d₀Fin k) = ∏ α : Idx₀, d₀ α := eIdx₀.prod_comp d₀
  have hd₀Fin_unit : IsUnit ((∏ k : Fin (2 * s - 1), d₀Fin k : ℤ) : ZMod 3) := by
    have hp3_fact : Fact (Nat.Prime 3) := ⟨hp3⟩
    rw [isUnit_iff_ne_zero, hd₀Fin_prod]
    intro h0; exact hd₀_ndvd3 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0)
  have hR'_pair : ∀ r₁ r₂ : Fin N,
      ((R'.transpose * Matrix.diagonal d₀Fin * R') r₁ r₂ : ZMod 3) = 1 := by
    intro r₁ r₂
    have hmod_CDC : ((C.transpose * D * C) r₁ r₂ : ZMod 3) = 1 := by
      rw [hCDC]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, J, Matrix.of_apply,
        smul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one]
      have hh_zmod : (h : ZMod 3) ^ 4 = 1 := by
        have hp3_fact : Fact (Nat.Prime 3) := ⟨hp3⟩
        have hne : (h : ZMod 3) ≠ 0 := fun h0 ↦ by
          rw [← Int.cast_natCast] at h0
          exact hh3 (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (h : ℤ) 3).mp h0))
        have h2 := zmod3_sq_eq_one_of_ne_zero hne
        calc (h : ZMod 3) ^ 4 = ((h : ZMod 3) ^ 2) ^ 2 := by ring
          _ = 1 := by rw [h2, one_pow]
      have hn1_zmod : ((n : ZMod 3) + 1) = 0 := by
        have hp3_fact : Fact (Nat.Prime 3) := ⟨hp3⟩
        have hdvd3 : (3 : ℤ) ∣ (n + 1 : ℤ) := by
          have h3m := three_dvd_of_padicValNat_three_eq_one (by positivity : m * (m + 1) ≠ 0) hval3
          exact_mod_cast (show 3 ∣ n + 1 by
            rw [hn1_eq, show 4 * m * (m + 1) = 4 * (m * (m + 1)) by ring]
            exact dvd_mul_of_dvd_right h3m 4)
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdvd3
      rw [hh_zmod, one_mul, hn1_zmod]; by_cases hr : r₁ = r₂ <;> simp [hr]
    have hsplit_sum : (C.transpose * D * C) r₁ r₂ =
        (R'.transpose * Matrix.diagonal d₀Fin * R') r₁ r₂ +
          ∑ b : Fin n, C_blk (Fin.natAdd (N - n) b) r₁ *
            d₁ ((Fintype.equivFinOfCardEq hIdx₁_card).symm b) *
            C_blk (Fin.natAdd (N - n) b) r₂ := by
      have hC_sum : (C.transpose * D * C) r₁ r₂ =
          ∑ i : Fin ((N - n) + n), C_blk i r₁ * dAll (eRow i) * C_blk i r₂ := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.diagonal_apply, C_blk,
          Matrix.submatrix_apply, id_eq]
        rw [← (finCongr hN_eq).sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (finCongr hN_eq i)]
        · simp [eAll, mul_assoc]
        · intro l _ hli; exact mul_eq_zero_of_right _
            (ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (congrArg Fin.val h)) hli)
        · intro hi; exact absurd (Finset.mem_univ _) hi
      rw [hC_sum, Fin.sum_univ_add]; refine congrArg₂ (· + ·) ?_ ?_
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, R', R, Matrix.submatrix_apply, id_eq,
          Matrix.diagonal_apply, d₀Fin, eIdx₀, Equiv.trans_apply, Function.comp_apply]
        rw [← (finCongr hN_sub_eq.symm).sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp [eRow, finSumFinEquiv_symm_apply_castAdd, dAll, mul_assoc]
        · intro l _ hla; exact mul_eq_zero_of_right _
            (ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (congrArg Fin.val h)) hla)
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [eRow, finSumFinEquiv_symm_apply_natAdd, dAll]
    have htail_dvd3 : (3 : ℤ) ∣ ∑ b : Fin n, C_blk (Fin.natAdd (N - n) b) r₁ *
        d₁ ((Fintype.equivFinOfCardEq hIdx₁_card).symm b) *
        C_blk (Fin.natAdd (N - n) b) r₂ := by
      refine Finset.dvd_sum fun b _ ↦ ?_
      have hd₁_dvd : (3 : ℤ) ∣ d₁ ((Fintype.equivFinOfCardEq hIdx₁_card).symm b) := by
        rcases (Fintype.equivFinOfCardEq hIdx₁_card).symm b with _ | i
        · exact ⟨3 * u 0 ^ 2, by dsimp only [d₁]; ring⟩
        · exact ⟨2 * u 0 * uTail i, by dsimp only [d₁]; ring⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd₁_dvd _) _
    have htail_zero : ((∑ b : Fin n, C_blk (Fin.natAdd (N - n) b) r₁ *
        d₁ ((Fintype.equivFinOfCardEq hIdx₁_card).symm b) *
        C_blk (Fin.natAdd (N - n) b) r₂ : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr htail_dvd3
    have hcast : ((C.transpose * D * C) r₁ r₂ : ZMod 3) =
        ((R'.transpose * Matrix.diagonal d₀Fin * R') r₁ r₂ : ZMod 3) +
          ((∑ b : Fin n, C_blk (Fin.natAdd (N - n) b) r₁ *
            d₁ ((Fintype.equivFinOfCardEq hIdx₁_card).symm b) *
            C_blk (Fin.natAdd (N - n) b) r₂ : ℤ) : ZMod 3) :=
      (congrArg (Int.cast : ℤ → ZMod 3) hsplit_sum).trans (Int.cast_add _ _)
    have hsum_eq := hcast.symm.trans hmod_CDC; linear_combination hsum_eq - htail_zero
  have hj'_lin :
      LinearIndependent (ZMod 3) (fun i : Fin s ↦ (R'.map (Int.cast : ℤ → ZMod 3)).col (j i)) :=
    linearIndependent_cols_submatrix_rows (finCongr hN_sub_eq.symm) R j hj_lin
  have hD₀_one := det_diag_modThree_eq_one_of_gram_allOnes hs2 hs_odd d₀Fin hd₀Fin_unit R'
    hR'_pair j hj'_lin
  rw [hd₀Fin_prod, hd₀_prod, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat] at hD₀_one
  have h2_pow : ((2 : ZMod 3) ^ ((n - 1) * (n - 2) / 2)) = -1 := by
    have hexp_odd : Odd ((n - 1) * (n - 2) / 2) := by
      have hn_repr : n = 8 * (n / 8) + 7 := by omega
      have h1 : 8 * (n / 8) + 7 - 1 = 8 * (n / 8) + 6 := by omega
      have h2 : 8 * (n / 8) + 7 - 2 = 8 * (n / 8) + 5 := by omega
      have hprod_repr : (n - 1) * (n - 2) = 4 * (16 * (n / 8) ^ 2 + 22 * (n / 8) + 7) + 2 := by
        conv_lhs => rw [hn_repr, h1, h2]
        ring
      exact ⟨16 * (n / 8) ^ 2 + 22 * (n / 8) + 7, by omega⟩
    rw [show (2 : ZMod 3) = -1 by decide, hexp_odd.neg_one_pow]
  have hP_pow : ((Ptail : ZMod 3) ^ n) = (Ptail : ZMod 3) := by
    have hp3_fact : Fact (Nat.Prime 3) := ⟨hp3⟩
    have hP_ne : (Ptail : ZMod 3) ≠ 0 := fun h0 ↦ hd₀_ndvd3 (by
      rw [hd₀_prod]
      exact dvd_mul_of_dvd_right (dvd_pow ((ZMod.intCast_zmod_eq_zero_iff_dvd Ptail 3).mp h0)
        hn_pos.ne') _)
    generalize hPz : (Ptail : ZMod 3) = rp at hP_ne ⊢
    have hP_sq : rp ^ 2 = 1 := zmod3_sq_eq_one_of_ne_zero hP_ne
    have hn_split : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hn_split, pow_add, pow_mul, hP_sq, one_pow, one_mul, pow_one]
  rw [h2_pow, hP_pow] at hD₀_one
  have hP_neg1 : (Ptail : ZMod 3) = -1 := by
    calc (Ptail : ZMod 3) = -((-1 : ZMod 3) * (Ptail : ZMod 3)) := by ring
      _ = -1 := by rw [hD₀_one]
  rw [← hPtail_eq]; exact (ZMod.intCast_eq_intCast_iff _ _ 3).mp (by simpa using hP_neg1)

/-! ### 3. Lemma 5.6: Residue of $(\det \Lambda) / 3$ Modulo $3$ -/

/-- **Lemma 5.6** (`\label{lem:determinant-residue}`, eqs. (5.15)–(5.17)). Under the assumptions
of Lemma 5.4(ii), $(\det \Lambda) / 3 \equiv 2 \pmod{3}$. -/
theorem det_div_three_modEq_two {m : ℕ} (hm : 0 < m)
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (hmod3 : m % 3 = 0) (hval3 : padicValNat 3 (m * (m + 1)) = 1)
    (hne : sylowSubgroup (middleSubgroup X) 3 ≠ ⊥) :
    ((Nat.card (ZLattice.DiscriminantGroup (designLattice X)) / 3 : ℕ) : ℤ) ≡ 2 [ZMOD 3] := by
  classical
  have hp3 : Nat.Prime 3 := prime_three; have := discreteTopology_designLattice hX
  have := isZLattice_designLattice hm hX; have hint := isIntegral_designLattice hX
  let n := paramN m; have hn7 : 7 ≤ n := seven_le_paramN hm; have hn_pos : 0 < n := by omega
  have : NeZero (paramN m) := ⟨hn_pos.ne'⟩; have : NeZero n := ⟨hn_pos.ne'⟩
  let e : Basis (Fin n) ℤ (designLattice X) :=
    (Module.finBasisOfFinrankEq ℤ (ZLattice.ratModel hint)
      (by rw [ZLattice.finrank_ratModel]; simp [n])).map (ZLattice.ratModelCarrierEquiv hint).symm
  let B : Matrix (Fin n) (Fin n) ℤ := LinearMap.BilinForm.toMatrix e hint.integralForm
  have hB_symm : B.IsSymm := by
    ext i j; simp only [B, Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
    exact hint.isSymm_integralForm.eq (e j) (e i)
  have hB_det_card : B.det = Nat.card (ZLattice.DiscriminantGroup (designLattice X)) :=
    hint.det_toMatrix_integralForm e
  have := hint.finite_discriminantGroup
  have hB_det_ne : B.det ≠ 0 := by rw [hB_det_card]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨P₀, a₀, u₀, hP₀_det, hu₀_ndvd, hP₀_diag⟩ :=
    exists_congruent_diagonal_three_coprime B hB_symm hB_det_ne
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort a₀)
  let P : Matrix (Fin n) (Fin n) ℤ := P₀.submatrix id σ
  let a : Fin n → ℕ := a₀ ∘ σ; let u : Fin n → ℤ := u₀ ∘ σ
  have hP_det : ¬ (3 : ℤ) ∣ P.det := by
    rw [Matrix.det_permute' σ P₀]; intro hd
    have hsign_mul : (Equiv.Perm.sign σ : ℤ) * ((Equiv.Perm.sign σ : ℤ) * P₀.det) = P₀.det := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    exact hP₀_det (hsign_mul ▸ dvd_mul_of_dvd_right hd _)
  have hu_ndvd : ∀ j : Fin n, ¬ (3 : ℤ) ∣ u j := fun j ↦ hu₀_ndvd (σ j)
  have ha_anti : Antitone a := fun _ _ hij ↦ Tuple.monotone_sort a₀ (Fin.rev_le_rev.mpr hij)
  have hP_diag : P.transpose * B * P = Matrix.diagonal (fun j ↦ (3 : ℤ) ^ a j * u j) := by
    ext i j; simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply, a, u, Function.comp_apply]
    have hcongr := congrFun (congrFun hP₀_diag (σ i)) (σ j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at hcongr
    rw [hcongr]; by_cases hij : i = j <;> simp [hij, σ.injective.eq_iff]
  let vVec : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ ∑ k : Fin n, (P k j : ℝ) • (e k : EuclideanSpace ℝ (Fin n))
  have hv_inner : ∀ i j : Fin n, ⟪vVec i, vVec j⟫ = ((P.transpose * B * P) i j : ℝ) := by
    intro i j; simp only [vVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, B, LinearMap.BilinForm.toMatrix_apply,
      Int.cast_sum, Int.cast_mul, hint.integralForm_cast]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hv_orth : ∀ i j : Fin n, i ≠ j → ⟪vVec i, vVec j⟫ = 0 := fun i j hij ↦ by
    rw [hv_inner, hP_diag, Matrix.diagonal_apply_ne _ hij, Int.cast_zero]
  have hv_norm : ∀ j : Fin n, ⟪vVec j, vVec j⟫ = (3 : ℝ) ^ a j * (u j : ℝ) := fun j ↦ by
    rw [hv_inner, hP_diag, Matrix.diagonal_apply_eq]; push_cast; rfl
  have hv_ne0 : ∀ j : Fin n, vVec j ≠ 0 := fun j h0 ↦ by
    have hnorm0 : ⟪vVec j, vVec j⟫ = 0 := by simp [h0]
    rw [hv_norm] at hnorm0
    have hu_ne : (u j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun hu0 ↦ hu_ndvd j ⟨0, by simp [hu0]⟩
    exact absurd hnorm0 (mul_ne_zero (pow_ne_zero _ (by norm_num)) hu_ne)
  have hv_lin : LinearIndependent ℝ vVec :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne0 (fun i j hij ↦ hv_orth i j hij)
  let v : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank hv_lin (by simp)
  have hv_apply : ∀ j : Fin n, v j = vVec j := fun j ↦ by simp [v]
  have hdet_rel : P.det ^ 2 * B.det = (3 : ℤ) ^ (∑ j : Fin n, a j) * (∏ j : Fin n, u j) := by
    have h1 := congrArg Matrix.det hP_diag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h1; linarith
  have hB_val3 : padicValNat 3 B.det.natAbs = 1 := by
    rw [hB_det_card, Int.natAbs_natCast]
    exact (card_sylowSubgroup_three_eq_three_and_padicValNat_det_eq_one hm hX hmod3 hval3 hne).2
  have hsum_a : ∑ j : Fin n, a j = 1 := by
    have habs := congrArg Int.natAbs hdet_rel
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at habs
    have hP_ndvd_nat : ¬ 3 ∣ P.det.natAbs := fun hd ↦ hP_det (Int.natCast_dvd.mpr hd)
    have hu_prod_ndvd : ¬ 3 ∣ (∏ j : Fin n, u j).natAbs := by
      intro hd
      obtain ⟨j, _, hj⟩ := Prime.exists_mem_finset_dvd Int.prime_three (Int.natCast_dvd.mpr hd)
      exact hu_ndvd j hj
    have hP_ne0 : P.det ≠ 0 := fun h0 ↦ hP_det ⟨0, by simp [h0]⟩
    have hu_prod_ne0 : (∏ j : Fin n, u j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ hu_ndvd j ⟨0, by simp [h0]⟩
    have hfac := congrArg (fun x : ℕ ↦ x.factorization 3) habs
    rw [Nat.factorization_mul (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hP_ne0))
        (Int.natAbs_ne_zero.mpr hB_det_ne),
      Nat.factorization_mul (by positivity) (Int.natAbs_ne_zero.mpr hu_prod_ne0),
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd hP_ndvd_nat,
      Nat.factorization_eq_zero_of_not_dvd hu_prod_ndvd,
      show Int.natAbs 3 = 3 from rfl, hp3.factorization_self] at hfac
    rw [factorization_three_eq] at hB_val3; rw [hB_val3] at hfac; simp at hfac; omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have ha_zero_all : ∀ j : Fin n, j ≠ i₀ → a j = 0 := by
    intro j hj; have hle0 : a j ≤ a i₀ := ha_anti (Fin.zero_le j)
    have hsum_ge : a i₀ + a j ≤ ∑ k : Fin n, a k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      omega
    omega
  have ha0_eq : a i₀ = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
    have hrest : ∑ j ∈ Finset.univ.erase i₀, a j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ ha_zero_all j (Finset.ne_of_mem_erase hj)
    omega
  let h : ℕ := P.det.natAbs
  have hh_pos : 0 < h := Int.natAbs_pos.mpr fun h0 ↦ hP_det ⟨0, by simp [h0]⟩
  have hh3 : ¬ 3 ∣ h := fun hd ↦ hP_det (Int.natCast_dvd.mpr hd)
  let sgn : ℤ := if 0 ≤ P.det then 1 else -1
  have hsgn_mul : sgn * P.det = (h : ℤ) := by
    dsimp only [sgn, h]; split_ifs with hnonneg
    · rw [one_mul, Int.natAbs_of_nonneg hnonneg]
    · push Not at hnonneg; rw [Int.ofNat_natAbs_of_nonpos hnonneg.le]; ring
  let Q : Matrix (Fin n) (Fin n) ℤ := sgn • P.adjugate
  have hPQ : P * Q = (h : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, ← mul_smul, hsgn_mul]
  have he_from_v : ∀ k : Fin n,
      ∑ j : Fin n, (Q j k : ℝ) • v j = (h : ℝ) • (e k : EuclideanSpace ℝ (Fin n)) := by
    intro k; simp_rw [hv_apply, vVec, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    have hcoeff : ∀ l : Fin n,
        (∑ j : Fin n, (Q j k : ℝ) * (P l j : ℝ)) = if l = k then (h : ℝ) else 0 := by
      intro l; have hPQ_lk := congrArg (Int.cast (R := ℝ)) (congrFun (congrFun hPQ l) k)
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum,
        Int.cast_mul, Int.cast_ite, Int.cast_natCast, Int.cast_zero] at hPQ_lk
      simpa [mul_comm] using hPQ_lk
    simp_rw [← Finset.sum_smul, hcoeff, ite_smul, zero_smul]; simp [Finset.sum_ite_eq']
  have htail_mod : (∏ j ∈ Finset.univ.erase i₀, u j) ≡ -1 [ZMOD 3] := by
    have ha0_zero : a 0 = 0 + 1 := ha0_eq
    refine prod_tail_units_modEq_neg_one hm hX hval3 v
      (fun i j hij ↦ by rw [hv_apply, hv_apply]; exact hv_orth i j hij) u hu_ndvd
      (by rw [hv_apply, hv_norm, ha0_zero]; push_cast; ring)
      (fun j hj ↦ by rw [hv_apply, hv_norm, ha_zero_all j hj]; simp) h hh_pos hh3 ?_
    intro x hx; let xL : designLattice X := ⟨x, Submodule.subset_span hx⟩
    let z : Fin n → ℤ := fun k ↦ e.repr xL k
    have hx_eq : (x : EuclideanSpace ℝ (Fin n)) =
        ∑ k : Fin n, (z k : ℝ) • (e k : EuclideanSpace ℝ (Fin n)) := by
      have h2 := congrArg Subtype.val (e.sum_repr xL).symm
      simpa only [xL, Submodule.coe_sum, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] using h2
    refine ⟨fun j ↦ ∑ k : Fin n, Q j k * z k, ?_⟩; rw [hx_eq, Finset.smul_sum]
    have hterm : ∀ k : Fin n, (h : ℝ) • ((z k : ℝ) • (e k : EuclideanSpace ℝ (Fin n))) =
        ∑ j : Fin n, ((Q j k * z k : ℤ) : ℝ) • v j := fun k ↦ by
      rw [smul_comm (h : ℝ), ← he_from_v k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; push_cast; ring_nf
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul]; push_cast; rfl
  let α : EuclideanSpace ℝ (Fin n) := ((h : ℝ) / (3 * (u i₀ : ℝ))) • v i₀
  have hu0_ne_r : (u i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ hu_ndvd i₀ ⟨0, by simp [h0]⟩
  have h3u_ne : 3 * (u i₀ : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hu0_ne_r
  have hα_dual : α ∈ ZLattice.dual (designLattice X) := by
    refine ZLattice.mem_dual.mpr fun y hy ↦ ?_
    let yL : designLattice X := ⟨y, hy⟩; let z : Fin n → ℤ := fun k ↦ e.repr yL k
    have hy_eq : (y : EuclideanSpace ℝ (Fin n)) =
        ∑ k : Fin n, (z k : ℝ) • (e k : EuclideanSpace ℝ (Fin n)) := by
      have h1 := congrArg Subtype.val (e.sum_repr yL).symm
      simpa only [yL, Submodule.coe_sum, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] using h1
    have hα_ek : ∀ k : Fin n, ⟪α, (e k : EuclideanSpace ℝ (Fin n))⟫ = (Q i₀ k : ℝ) := by
      intro k
      have hmul : (h : ℝ) * ⟪v i₀, (e k : EuclideanSpace ℝ (Fin n))⟫ =
          (Q i₀ k : ℝ) * (3 * (u i₀ : ℝ)) := by
        have h1 : ⟪v i₀, (h : ℝ) • (e k : EuclideanSpace ℝ (Fin n))⟫ =
            ⟪v i₀, ∑ j : Fin n, (Q j k : ℝ) • v j⟫ := congrArg (inner ℝ (v i₀)) (he_from_v k).symm
        rw [inner_smul_right, inner_sum,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h1
        have hrest : (∑ j ∈ Finset.univ.erase i₀, ⟪v i₀, (Q j k : ℝ) • v j⟫) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [inner_smul_right, hv_apply, hv_apply,
              hv_orth i₀ j (Finset.ne_of_mem_erase hj).symm, mul_zero]
        rw [hrest, add_zero, inner_smul_right, hv_apply, hv_norm, ha0_eq, pow_one, ← hv_apply] at h1
        linarith
      dsimp only [α]; rw [inner_smul_left, conj_trivial]; field_simp [h3u_ne]; linarith
    refine ⟨∑ k : Fin n, Q i₀ k * z k, ?_⟩
    rw [hy_eq, inner_sum]; simp_rw [inner_smul_right, hα_ek]
    push_cast; refine Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨J, hJ⟩ := twelve_dvd_quartic_norm_of_mem_dual hm hX hα_dual
  have hα_norm : ⟪α, α⟫ = (h : ℝ) ^ 2 / (3 * (u i₀ : ℝ)) := by
    dsimp only [α]; rw [inner_smul_left, inner_smul_right, conj_trivial, hv_apply, hv_norm, ha0_eq]
    field_simp [h3u_ne]
  rw [hα_norm] at hJ
  have hint_u0 : (m * (m + 1) : ℤ) * (h : ℤ) ^ 2 * ((h : ℤ) ^ 2 - (paramD m : ℤ) * u i₀) =
      9 * (4 * u i₀ ^ 2 * J) := by
    refine Int.cast_injective (α := ℝ) ?_
    have hmul := congrArg (fun x : ℝ ↦ x * (3 * (u i₀ : ℝ) ^ 2)) hJ
    field_simp [h3u_ne] at hmul; push_cast; linarith
  have hp3_fact : Fact (Nat.Prime 3) := ⟨hp3⟩
  have hh_sq : (h : ZMod 3) ^ 2 = 1 := by
    have hne : (h : ZMod 3) ≠ 0 := fun hz ↦ by
      rw [← Int.cast_natCast] at hz
      exact hh3 (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (h : ℤ) 3).mp hz))
    exact zmod3_sq_eq_one_of_ne_zero hne
  have hu0_zmod : (u i₀ : ZMod 3) = 1 := by
    obtain ⟨M₀, hM₀, hM₀_ndvd⟩ := exists_three_mul_coprime_of_val_one hm hval3
    have hint_cancel : M₀ * (h : ℤ) ^ 2 * ((h : ℤ) ^ 2 - (paramD m : ℤ) * u i₀) =
        3 * (4 * u i₀ ^ 2 * J) := by rw [hM₀] at hint_u0; linarith
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨4 * u i₀ ^ 2 * J, hint_cancel⟩
    push_cast at h0
    have hM₀_ne : (M₀ : ZMod 3) ≠ 0 := fun hz ↦
      hM₀_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz)
    have hh2_ne : (h : ZMod 3) ^ 2 ≠ 0 := by rw [hh_sq]; exact one_ne_zero
    have hsub0 : (h : ZMod 3) ^ 2 - ((paramD m : ℤ) : ZMod 3) * (u i₀ : ZMod 3) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hM₀_ne hh2_ne)
    have hd_one : ((paramD m : ℤ) : ZMod 3) = 1 := by
      rw [paramD_def]; push_cast
      have hm0 : (m : ZMod 3) = 0 := by
        rw [← Int.cast_natCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m : ℤ) 3).mpr
          (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hmod3))
      rw [hm0]; simp
    rw [hh_sq, hd_one, one_mul] at hsub0; exact (sub_eq_zero.mp hsub0).symm
  have h3dvd_card : 3 ∣ Nat.card (ZLattice.DiscriminantGroup (designLattice X)) :=
    three_dvd_of_padicValNat_three_eq_one Nat.card_pos.ne'
      (card_sylowSubgroup_three_eq_three_and_padicValNat_det_eq_one hm hX hmod3 hval3 hne).2
  have hdiv_rel : (h : ℤ) ^ 2 *
      ((Nat.card (ZLattice.DiscriminantGroup (designLattice X)) / 3 : ℕ) : ℤ) =
      u i₀ * ∏ j ∈ Finset.univ.erase i₀, u j := by
    have hB_eq : B.det =
        3 * ((Nat.card (ZLattice.DiscriminantGroup (designLattice X)) / 3 : ℕ) : ℤ) := by
      rw [hB_det_card]; exact_mod_cast (Nat.mul_div_cancel' h3dvd_card).symm
    rw [(Int.natAbs_sq P.det).symm, hB_eq, hsum_a, pow_one,
      ← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i₀)] at hdet_rel
    linarith
  have hcast_rel := congrArg (Int.cast : ℤ → ZMod 3) hdiv_rel; push_cast at hcast_rel
  have htail_zmod' : (∏ j ∈ Finset.univ.erase i₀, (u j : ZMod 3)) = -1 := by
    rw [← Int.cast_prod]; simpa [i₀] using (ZMod.intCast_eq_intCast_iff _ _ 3).mpr htail_mod
  rw [hh_sq, one_mul, hu0_zmod, one_mul, htail_zmod'] at hcast_rel
  exact (ZMod.intCast_eq_intCast_iff _ _ 3).mp (hcast_rel.trans rfl)

/-! ### 4. Theorem 1.2: Second Arithmetic Nonexistence Condition -/

private lemma prod_im_eq_zero_second {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, (f i).im = 0) : (∏ i ∈ s, f i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Complex.mul_im, hf a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]; ring

private lemma gaussSumSubgroup_im_eq_zero_of_two_mul_int {m : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (H : AddSubgroup (ZLattice.DiscriminantGroup (gammaLattice X))) [Finite H]
    (hnorm : ∀ γ ∈ H, ∃ (α : EuclideanSpace ℝ (Fin (paramN m)))
      (hα : α ∈ ZLattice.dual (designLattice X)),
      (Submodule.Quotient.mk ⟨Real.sqrt 2 • α, (gammaLattice_le_sqrt_two_dual hX).2
        (Submodule.smul_mem_pointwise_smul α (Real.sqrt 2) _ hα)⟩ :
        ZLattice.DiscriminantGroup (gammaLattice X)) = γ ∧ ∃ k : ℤ, 2 * ⟪α, α⟫ = k) :
    (gaussSumSubgroup (gammaLattice X) (isEven_gammaLattice hX) H).im = 0 := by
  let _ := Fintype.ofFinite H
  have hterm (γ : H) : (Complex.exp (Real.pi * Complex.I *
      ((‖((Quot.out (γ : ZLattice.DiscriminantGroup (gammaLattice X)) :
          ZLattice.dual (gammaLattice X)) :
        EuclideanSpace ℝ (Fin (paramN m)))‖ ^ 2 : ℝ) : ℂ))).im = 0 := by
    obtain ⟨α, hα, hmk, k, hk⟩ := hnorm γ.1 γ.2
    rw [← cexp_pi_mul_I_norm_sq_eq_of_mk_eq (isEven_gammaLattice hX) hmk]
    have hsq : ‖((⟨Real.sqrt 2 • α, (gammaLattice_le_sqrt_two_dual hX).2
        (Submodule.smul_mem_pointwise_smul α (Real.sqrt 2) _ hα)⟩ :
        ZLattice.dual (gammaLattice X)) : EuclideanSpace ℝ (Fin (paramN m)))‖ ^ 2 = (k : ℝ) := by
      change ‖Real.sqrt 2 • α‖ ^ 2 = (k : ℝ)
      rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, conj_trivial,
        ← mul_assoc, Real.mul_self_sqrt (by norm_num), hk]
    have hexp : Real.pi * Complex.I * ((k : ℝ) : ℂ) =
        (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsq, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.sin_int_mul_pi, Complex.ofReal_zero, zero_mul, Complex.add_im,
      Complex.ofReal_im, Complex.zero_im, add_zero]
  rw [gaussSumSubgroup_def, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im,
    Complex.im_sum, Finset.sum_eq_zero fun γ _ ↦ hterm γ]; ring

/-- **Theorem 1.2** (`\label{thm:second}`). Let $m$ be a positive even integer satisfying
$m \equiv 0 \pmod{3}$, $\nu_3(m(m + 1)) = 1$, $\nu_2(m(m + 1)) \le 5$, and
$\nu_p(m(m + 1)) \le 1$ for every prime $p \ge 5$ with $p \not\equiv 1 \pmod{12}$. Then there is
no tight spherical $5$-design in dimension $n = (2m + 1)^2 - 2$. -/
theorem not_exists_tightSphericalFiveDesign_of_mod_three_eq_zero {m : ℕ}
    (hm : 0 < m) (heven : Even m) (hmod3 : m % 3 = 0)
    (hval3 : padicValNat 3 (m * (m + 1)) = 1) (hval2 : padicValNat 2 (m * (m + 1)) ≤ 5)
    (hvalp : ∀ p : ℕ, p.Prime → 5 ≤ p → p % 12 ≠ 1 → padicValNat p (m * (m + 1)) ≤ 1) :
    ¬ ∃ x : Fin (paramN m * (paramN m + 1)) → Quadrature.UnitSphere (paramN m - 1),
      IsTightSphericalFiveDesign (paramN m) x := by
  rintro ⟨x, hx⟩; obtain ⟨X, hX⟩ := exists_isScaledHalfDesign_of_isTightSphericalFiveDesign hm x hx
  have := discreteTopology_gammaLattice hX; have := isZLattice_gammaLattice hm hX
  have := (isEven_gammaLattice hX).isIntegral.finite_discriminantGroup
  have := discreteTopology_designLattice hX; have := isZLattice_designLattice hm hX
  have := (isIntegral_designLattice hX).finite_discriminantGroup
  have := finite_middleSubgroup hm hX
  have hSyl_fin : ∀ p : ℕ, Finite (sylowSubgroup (middleSubgroup X) p) := fun p ↦
    Finite.of_injective (fun y : sylowSubgroup (middleSubgroup X) p ↦
      (y : ZLattice.DiscriminantGroup (gammaLattice X))) Subtype.val_injective
  have hprime_ge5 : ∀ (p : ℕ), p.Prime → p ≠ 2 → p ≠ 3 → 5 ≤ p := fun p hp h2 h3 ↦ by
    have := hp.two_le; have : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
    omega
  have hne3 : sylowSubgroup (middleSubgroup X) 3 ≠ ⊥ := by
    intro hbot3
    have hfactor_im : ∀ p ∈ (Nat.card (middleSubgroup X)).primeFactors,
        (@gaussSumSubgroup _ _ _ (gammaLattice X) (isEven_gammaLattice hX)
          (sylowSubgroup (middleSubgroup X) p) _).im = 0 := by
      intro p hp_mem; have hp := Nat.prime_of_mem_primeFactors hp_mem
      by_cases hp2 : p = 2
      · subst hp2; exact gaussSumSubgroup_im_eq_zero_of_two_mul_int hX _
          (two_mul_norm_sq_mem_int_of_padicValNat_two_le_five hm hX hval2).1
      · by_cases hp3 : p = 3
        · subst hp3
          have : Subsingleton (sylowSubgroup (middleSubgroup X) 3) := by rw [hbot3]; infer_instance
          rw [gaussSumSubgroup_eq_one_of_subsingleton]; simp
        · have hp5 : 5 ≤ p := hprime_ge5 p hp hp2 hp3
          by_cases hp12 : p % 12 = 1
          · refine gaussSumSubgroup_im_eq_zero_of_prime_pow
              (k := (Nat.card (middleSubgroup X)).factorization p)
              (gammaLattice X) (isEven_gammaLattice hX) hp (show p % 4 = 1 by omega) _ ?_
            rw [Nat.card_congr (sylowSubgroupEquivPrimary (middleSubgroup X) p).toEquiv,
              TauCeti.AddCommGroup.natCard_primaryComponent _ hp]
          · have hbotp := sylowSubgroup_middleSubgroup_eq_bot_of_five_le_prime
              hm hX hp hp5 (hvalp p hp hp5 hp12)
            have : Subsingleton (sylowSubgroup (middleSubgroup X) p) := by
              rw [hbotp]; infer_instance
            rw [gaussSumSubgroup_eq_one_of_subsingleton]; simp
    have him_zero : (@gaussSumSubgroup _ _ _ (gammaLattice X) (isEven_gammaLattice hX)
        (middleSubgroup X) (finite_middleSubgroup hm hX)).im = 0 := by
      rw [gaussSumSubgroup_eq_prod_sylowSubgroup]; exact prod_im_eq_zero_second _ _ hfactor_im
    have him_neg_one := congrArg Complex.im (gaussSumSubgroup_middleSubgroup_eq_neg_I hm hX heven)
    simp [him_zero] at him_neg_one
  have hp3 : Nat.Prime 3 := prime_three
  have hval_det :=
    (card_sylowSubgroup_three_eq_three_and_padicValNat_det_eq_one hm hX hmod3 hval3 hne3).2
  have hmod_det := det_div_three_modEq_two hm hX hmod3 hval3 hne3
  let D := Nat.card (ZLattice.DiscriminantGroup (designLattice X))
  have hD_pos : 0 < D := Nat.card_pos
  have h3dvd_D : 3 ∣ D := three_dvd_of_padicValNat_three_eq_one hD_pos.ne' hval_det
  have hQ_pos : 0 < D / 3 := Nat.div_pos (Nat.le_of_dvd hD_pos h3dvd_D) (by norm_num)
  have hD_eq : D = 3 * (D / 3) := (Nat.mul_div_cancel' h3dvd_D).symm
  have hp3_fact : Fact (Nat.Prime 3) := ⟨hp3⟩
  have hprod_zmod : ((D / 3 : ℕ) : ZMod 3) =
      ∏ p ∈ (D / 3).primeFactors, ((p ^ ((D / 3).factorization p) : ℕ) : ZMod 3) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hQ_pos.ne']
    simp [Finsupp.prod, Nat.cast_prod, Nat.cast_pow]
  have hfac_one : ∀ p ∈ (D / 3).primeFactors,
      ((p ^ ((D / 3).factorization p) : ℕ) : ZMod 3) = 1 := by
    intro p hp_mem; have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd_Q : p ∣ D / 3 := Nat.dvd_of_mem_primeFactors hp_mem
    have hpdvd_D : p ∣ D := dvd_trans hpdvd_Q (Nat.div_dvd_of_dvd h3dvd_D)
    by_cases hp2 : p = 2
    · subst hp2; have heven_D2 := (two_mul_norm_sq_mem_int_of_padicValNat_two_le_five hm hX hval2).2
      change Even (padicValNat 2 D) at heven_D2
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two] at heven_D2
      have hfac_eq : D.factorization 2 = (D / 3).factorization 2 := by
        conv_lhs => rw [hD_eq]
        rw [Nat.factorization_mul (by norm_num) hQ_pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), zero_add]
      obtain ⟨k, hk⟩ := heven_D2
      rw [← hfac_eq, hk, ← two_mul, pow_mul, Nat.cast_pow,
        show ((2 ^ 2 : ℕ) : ZMod 3) = 1 from rfl, one_pow]
    · by_cases hp3' : p = 3
      · subst hp3'; exfalso
        have hD_fac3 : D.factorization 3 = 1 := (factorization_three_eq 1).mp hval_det
        have hfac_eq : D.factorization 3 = 1 + (D / 3).factorization 3 := by
          conv_lhs => rw [hD_eq]
          rw [Nat.factorization_mul (by norm_num) hQ_pos.ne', Finsupp.add_apply,
            hp3.factorization_self]
        have hpos_f : 1 ≤ (D / 3).factorization 3 :=
          (hp3.pow_dvd_iff_le_factorization hQ_pos.ne').mp (pow_one 3 ▸ hpdvd_Q)
        omega
      · have hp5 : 5 ≤ p := hprime_ge5 p hp hp2 hp3'
        have hp12 : p % 12 = 1 := by
          by_contra hp12_ne
          have hbotp := sylowSubgroup_middleSubgroup_eq_bot_of_five_le_prime
            hm hX hp hp5 (hvalp p hp hp5 hp12_ne)
          have hcard1 : Nat.card (sylowSubgroup (middleSubgroup X) p) = 1 := by
            rw [hbotp]; exact Nat.card_unique
          rw [Nat.card_congr (sylowSubgroupEquivPrimary (middleSubgroup X) p).toEquiv,
            TauCeti.AddCommGroup.natCard_primaryComponent _ hp] at hcard1
          have hndvd_mid : ¬ p ∣ Nat.card (middleSubgroup X) := fun hd ↦ by
            have hle := (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (pow_one p ▸ hd)
            have hge : p ^ 1 ≤ p ^ ((Nat.card (middleSubgroup X)).factorization p) :=
              pow_le_pow_right' hp.one_lt.le hle
            rw [hcard1, pow_one] at hge; omega
          have hndvd_D : ¬ p ∣ D := by
            dsimp only [D]; rw [card_discriminantGroup_designLattice hm hX]
            intro hd; rcases hp.dvd_mul.mp hd with hpow2 | hmid
            · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hpow2); omega
            · exact hndvd_mid hmid
          exact hndvd_D hpdvd_D
        have hp3_one : (p : ZMod 3) = 1 := by
          have : p % 3 = 1 := by omega
          rw [← Nat.mod_add_div p 3, this]; push_cast; simp [show (3 : ZMod 3) = 0 from rfl]
        rw [Nat.cast_pow, hp3_one, one_pow]
  rw [Finset.prod_eq_one hfac_one] at hprod_zmod
  have hmod1 : ((D / 3 : ℕ) : ℤ) ≡ 1 [ZMOD 3] := (ZMod.intCast_eq_intCast_iff _ _ 3).mp
    (by rw [Int.cast_natCast, Int.cast_one]; exact hprod_zmod)
  exact absurd (hmod1.symm.trans hmod_det) (by decide)

/-! ### 5. Concrete Specialization at $m = 96$ -/

/-- **Nonexistence at $m = 96$** (Section 1): there is no tight spherical $5$-design in dimension
$n = (2 \cdot 96 + 1)^2 - 2 = 37247$ (i.e., $37247 \cdot 37248$ points on $S^{37246}$). -/
theorem not_exists_tightSphericalFiveDesign_ninety_six :
    ¬ ∃ x : Fin (paramN 96 * (paramN 96 + 1)) → Quadrature.UnitSphere (paramN 96 - 1),
      IsTightSphericalFiveDesign (paramN 96) x := by
  refine not_exists_tightSphericalFiveDesign_of_mod_three_eq_zero (by omega) (by decide) (by decide)
    ?_ ?_ ?_
  · rw [factorization_three_eq, show 96 * (96 + 1) = 3 * 3104 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 3104)]
  · rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two,
      show 96 * (96 + 1) = 2 ^ 5 * 291 by norm_num,
      Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 291)]; simp
  · intro p hp hp5 hp12; rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    have hndvd : ¬ p ∣ 96 * (96 + 1) := by
      intro hd; rw [show 96 * (96 + 1) = 2 ^ 5 * 3 * 97 by norm_num] at hd
      rcases hp.dvd_mul.mp hd with h1 | h97
      · rcases hp.dvd_mul.mp h1 with h2 | h3
        · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 97)).mp h97; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; omega
end Papers.arxiv_2609_36725
