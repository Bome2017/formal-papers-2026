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

import TauCeti.Algebra.Group.Primary.Decomposition

/-!
# First Arithmetic Nonexistence Theorem for Tight Spherical $5$-Designs

This module formalizes Section 4 (`\label{sec:first}`, Lemma 4.1 and Theorem 1.1) and the
concrete parameter specialization $m = 16$ (Section 1) of Zili Xu, *Arithmetic Nonexistence
Conditions for Tight Spherical $5$-Designs* (`arXiv:2609.36725`), under standard Lean axioms.

## Main Results

* `Papers.«arxiv-2609.36725».sylowSubgroup_middleSubgroup_three_eq_bot`: Lemma 4.1
  (`\label{lem:three-trivial}`), triviality of $\mathrm{Syl}_3(\sqrt{2}\Lambda^*/\Gamma)$ when
  $3 \nmid m(m + 1)$.
* `Papers.«arxiv-2609.36725».not_exists_tightSphericalFiveDesign_of_mod_three_eq_one`: Theorem 1.1
  (`\label{thm:main}`), nonexistence of tight spherical $5$-designs in dimension
  $n = (2m + 1)^2 - 2$ when $m > 0$ is even, $m \equiv 1 \pmod{3}$, $\nu_2(m(m + 1)) \le 5$, and
  $\nu_p(m(m + 1)) \le 1$ for every prime $p \ge 7$ with $p \equiv 3 \pmod{4}$.
* `Papers.«arxiv-2609.36725».not_exists_tightSphericalFiveDesign_sixteen`: nonexistence of a
  tight spherical $5$-design at $m = 16$, i.e., $1087 \cdot 1088$ points on $S^{1086}$.
-/

@[expose] public section

noncomputable section

open Complex Finset Submodule
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2609_36725

private def sylowSubgroupEquivPrimary {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (p : ℕ) :
    sylowSubgroup H p ≃+ AddCommGroup.primaryComponent H p where
  toFun x := ⟨⟨x.1, ((mem_sylowSubgroup_iff H p x.1).mp x.2).1⟩,
    ((mem_sylowSubgroup_iff H p x.1).mp x.2).2.imp fun _ ha ↦ Subtype.ext ha⟩
  invFun x := ⟨x.1.1, (mem_sylowSubgroup_iff H p x.1.1).mpr
    ⟨x.1.2, x.2.imp fun _ ha ↦ congrArg Subtype.val ha⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma natCard_sylowSubgroup_eq_prime_pow {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) [Finite H] {p : ℕ} (hp : p.Prime) :
    Nat.card (sylowSubgroup H p) = p ^ ((Nat.card H).factorization p) := by
  rw [Nat.card_congr (sylowSubgroupEquivPrimary H p).toEquiv,
    TauCeti.AddCommGroup.natCard_primaryComponent H hp]

private lemma prod_im_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, (f i).im = 0) :
    (∏ i ∈ s, f i).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Complex.mul_im,
      hf a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    ring

private lemma gaussSumSubgroup_im_eq_zero_of_two_mul_norm_sq_int {m : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (H : AddSubgroup (ZLattice.DiscriminantGroup (gammaLattice X))) [Finite H]
    (hnorm : ∀ γ ∈ H,
      ∃ (α : EuclideanSpace ℝ (Fin (paramN m)))
        (hα : α ∈ ZLattice.dual (designLattice X)),
        (Submodule.Quotient.mk ⟨Real.sqrt 2 • α,
          (gammaLattice_le_sqrt_two_dual hX).2
            (Submodule.smul_mem_pointwise_smul α (Real.sqrt 2) _ hα)⟩ :
          ZLattice.DiscriminantGroup (gammaLattice X)) = γ ∧
        ∃ k : ℤ, 2 * ⟪α, α⟫ = k) :
    (gaussSumSubgroup (gammaLattice X) (isEven_gammaLattice hX) H).im = 0 := by
  let _ := Fintype.ofFinite H
  have hterm (γ : H) :
      (Complex.exp (Real.pi * Complex.I *
        ((‖((Quot.out (γ : ZLattice.DiscriminantGroup (gammaLattice X)) :
            ZLattice.dual (gammaLattice X)) :
          EuclideanSpace ℝ (Fin (paramN m)))‖ ^ 2 : ℝ) : ℂ))).im = 0 := by
    obtain ⟨α, hα, hmk, k, hk⟩ := hnorm γ.1 γ.2
    rw [← cexp_pi_mul_I_norm_sq_eq_of_mk_eq (isEven_gammaLattice hX) hmk]
    have hsq : ‖((⟨Real.sqrt 2 • α,
        (gammaLattice_le_sqrt_two_dual hX).2
          (Submodule.smul_mem_pointwise_smul α (Real.sqrt 2) _ hα)⟩ :
        ZLattice.dual (gammaLattice X)) :
        EuclideanSpace ℝ (Fin (paramN m)))‖ ^ 2 = (k : ℝ) := by
      change ‖Real.sqrt 2 • α‖ ^ 2 = (k : ℝ)
      rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, conj_trivial,
        ← mul_assoc, Real.mul_self_sqrt (by norm_num), hk]
    rw [hsq]
    have hexp : Real.pi * Complex.I * ((k : ℝ) : ℂ) =
        (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.sin_int_mul_pi]
    ring
  have hsum : (∑ γ : H, Complex.exp (Real.pi * Complex.I *
      ((‖((Quot.out (γ : ZLattice.DiscriminantGroup (gammaLattice X)) :
          ZLattice.dual (gammaLattice X)) :
        EuclideanSpace ℝ (Fin (paramN m)))‖ ^ 2 : ℝ) : ℂ))).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun γ _ ↦ hterm γ
  rw [gaussSumSubgroup_def, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, hsum]
  ring

private lemma prime_cases {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ (5 ≤ p ∧ p % 4 = 1) ∨ (7 ≤ p ∧ p % 4 = 3) := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · by_cases hp3 : p = 3
    · exact Or.inr (Or.inl hp3)
    · have hndvd2 : ¬ 2 ∣ p := fun hd ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      omega

/-! ### Lemma 4.1: Triviality of the $3$-Sylow Subgroup -/

/-- **Lemma 4.1** (`\label{lem:three-trivial}`). If $m > 0$ and $3 \nmid m(m + 1)$, then
$\mathrm{Syl}_3(\sqrt{2}\Lambda^*/\Gamma) = \{\Gamma\}$. -/
theorem sylowSubgroup_middleSubgroup_three_eq_bot {m : ℕ} (hm : 0 < m)
    {X : Finset (EuclideanSpace ℝ (Fin (paramN m)))} (hX : IsScaledHalfDesign m X)
    (hndvd : ¬ 3 ∣ m * (m + 1)) :
    sylowSubgroup (middleSubgroup X) 3 = ⊥ := by
  classical
  have hp3 : Nat.Prime 3 := by decide
  let _ : Fact (Nat.Prime 3) := ⟨hp3⟩
  refine sylowSubgroup_middleSubgroup_eq_bot_of_forall_int_norm hm hX hp3 fun γ hγ ↦ ?_
  obtain ⟨α, hα, rfl⟩ := (mem_middleSubgroup_iff hX γ).mp ((mem_sylowSubgroup_iff _ _ _).mp hγ).1
  refine ⟨α, hα, rfl, ?_⟩
  obtain ⟨q, hq, ⟨e, he⟩, hbound⟩ :=
    norm_sq_rat_of_mem_sylowSubgroup_middleSubgroup hm hX hp3 hα hγ
  by_cases hq0 : q = 0
  · subst hq0; exact ⟨0, by simpa using hq.symm⟩
  · have h6_fac : (6 * m * (m + 1)).factorization 3 = 1 := by
      have h6 : (6 : ℕ).factorization 3 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
          hp3.factorization_self, zero_add]
      rw [show 6 * m * (m + 1) = 6 * (m * (m + 1)) by ring,
        Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply, h6,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    have hb : 0 ≤ 2 * padicValRat 3 q + 1 := by
      have hb0 := hbound hq0
      rwa [Nat.padicValNat_def, ← Nat.factorization_def _ hp3, h6_fac] at hb0
    have hval_nonneg : (0 : ℤ) ≤ padicValRat 3 q := by omega
    have he0 : e = 0 := by
      by_contra he_ne
      have he_pos : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he_ne
      have hval_div : padicValRat 3 q = padicValRat 3 (q.num : ℚ) - padicValRat 3 (q.den : ℚ) := by
        conv_lhs => rw [(Rat.num_div_den q).symm]
        exact padicValRat.div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq0))
          (Nat.cast_ne_zero.mpr q.den_nz)
      have hp_dvd_den : 3 ∣ q.den := he ▸ dvd_pow_self 3 (by omega)
      have hp_ndvd_num : ¬ 3 ∣ q.num.natAbs := fun hd ↦
        hp3.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hd hp_dvd_den)
      have hnum_zero : padicValRat 3 (q.num : ℚ) = 0 := by
        rw [padicValRat.of_int, padicValInt,
          multiplicity_eq_zero_of_not_dvd hp_ndvd_num, Nat.cast_zero]
      have hden_val : padicValRat 3 (q.den : ℚ) = (e : ℤ) := by
        rw [he, Nat.cast_pow, padicValRat.pow ((3 : ℕ) : ℚ),
          padicValRat.self hp3.one_lt, mul_one]
      omega
    have hden1 : q.den = 1 := by rw [he, he0, pow_zero]
    refine ⟨q.num, ?_⟩
    rw [← hq]
    exact_mod_cast (show q = (q.num : ℚ) by
      have := (Rat.num_div_den q).symm; rwa [hden1, Nat.cast_one, div_one] at this)

/-! ### Theorem 1.1: First Arithmetic Nonexistence Condition -/

/-- **Theorem 1.1** (`\label{thm:main}`). Let $m$ be a positive even integer satisfying
$m \equiv 1 \pmod{3}$, $\nu_2(m(m + 1)) \le 5$, and $\nu_p(m(m + 1)) \le 1$ for every prime
$p \ge 7$ with $p \equiv 3 \pmod{4}$. Then there is no tight spherical $5$-design in dimension
$n = (2m + 1)^2 - 2$. -/
theorem not_exists_tightSphericalFiveDesign_of_mod_three_eq_one {m : ℕ}
    (hm : 0 < m) (heven : Even m) (hmod3 : m % 3 = 1)
    (hval2 : padicValNat 2 (m * (m + 1)) ≤ 5)
    (hvalp : ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 → padicValNat p (m * (m + 1)) ≤ 1) :
    ¬ ∃ x : Fin (paramN m * (paramN m + 1)) → Quadrature.UnitSphere (paramN m - 1),
      IsTightSphericalFiveDesign (paramN m) x := by
  rintro ⟨x, hx⟩
  obtain ⟨X, hX⟩ := exists_isScaledHalfDesign_of_isTightSphericalFiveDesign hm x hx
  have := discreteTopology_gammaLattice hX
  have := isZLattice_gammaLattice hm hX
  have := finite_middleSubgroup hm hX
  have := sylowSubgroup_finite (middleSubgroup X)
  have hprod := gaussSumSubgroup_eq_prod_sylowSubgroup
    (gammaLattice X) (isEven_gammaLattice hX) (middleSubgroup X)
  have hfactor_im : ∀ p ∈ (Nat.card (middleSubgroup X)).primeFactors,
      (@gaussSumSubgroup _ _ _ (gammaLattice X) (isEven_gammaLattice hX)
        (sylowSubgroup (middleSubgroup X) p) _).im = 0 := by
    intro p hp_mem
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    rcases prime_cases hp with rfl | rfl | ⟨_, hp4⟩ | ⟨hp7, hp4⟩
    · exact gaussSumSubgroup_im_eq_zero_of_two_mul_norm_sq_int hX _
        (two_mul_norm_sq_mem_int_of_padicValNat_two_le_five hm hX hval2).1
    · have hndvd3 : ¬ 3 ∣ m * (m + 1) := by
        intro hd
        rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd with h1 | h2 <;> omega
      have hbot := sylowSubgroup_middleSubgroup_three_eq_bot hm hX hndvd3
      have hsub : Subsingleton (sylowSubgroup (middleSubgroup X) 3) := by
        rw [hbot]; exact inferInstance
      rw [gaussSumSubgroup_eq_one_of_subsingleton]
      simp
    · exact gaussSumSubgroup_im_eq_zero_of_prime_pow
        (gammaLattice X) (isEven_gammaLattice hX) hp hp4
        (sylowSubgroup (middleSubgroup X) p)
        (natCard_sylowSubgroup_eq_prime_pow (middleSubgroup X) hp)
    · have hbot := sylowSubgroup_middleSubgroup_eq_bot_of_five_le_prime
        hm hX hp (by omega) (hvalp p hp hp7 hp4)
      have hsub : Subsingleton (sylowSubgroup (middleSubgroup X) p) := by
        rw [hbot]; exact inferInstance
      rw [gaussSumSubgroup_eq_one_of_subsingleton]
      simp
  have him_zero :
      (@gaussSumSubgroup _ _ _ (gammaLattice X) (isEven_gammaLattice hX)
        (middleSubgroup X) (finite_middleSubgroup hm hX)).im = 0 := by
    rw [hprod]
    exact prod_im_eq_zero _ _ hfactor_im
  have hphase := gaussSumSubgroup_middleSubgroup_eq_neg_I hm hX heven
  have him_neg_one := congrArg Complex.im hphase
  simp [him_zero] at him_neg_one

/-! ### Concrete Specialization at $m = 16$ -/

/-- **Nonexistence at $m = 16$** (Section 1): there is no tight spherical $5$-design in dimension
$n = (2 \cdot 16 + 1)^2 - 2 = 1087$ (i.e., $1087 \cdot 1088$ points on $S^{1086}$). -/
theorem not_exists_tightSphericalFiveDesign_sixteen :
    ¬ ∃ x : Fin (paramN 16 * (paramN 16 + 1)) → Quadrature.UnitSphere (paramN 16 - 1),
      IsTightSphericalFiveDesign (paramN 16) x := by
  refine not_exists_tightSphericalFiveDesign_of_mod_three_eq_one
    (by omega) (by decide) (by decide) ?_ ?_
  · rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]
    have h272 : 16 * (16 + 1) = 2 ^ 4 * 17 := by norm_num
    rw [h272, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 17)]
    omega
  · intro p hp _ hp4
    have hndvd : ¬ p ∣ 16 * (16 + 1) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h16 | h17
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h16))
        omega
      · have hp17 : p = 17 :=
          (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h17
        omega
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
    norm_num

end Papers.arxiv_2609_36725

end
