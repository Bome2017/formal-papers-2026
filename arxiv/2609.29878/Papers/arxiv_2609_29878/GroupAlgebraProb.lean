module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.GroupTheory.FiniteAbelian.Olson
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Defs
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Group.Primary.Decomposition
import TauCeti.NumberTheory.LcmUpto

/-!
# Algebraic and Probabilistic Engine for the Rank–Exponent Davenport Bound

This module formalizes the group-algebraic, character-theoretic, probabilistic, and Sylow–Hall
decomposition machinery behind the uniform rank–exponent Davenport constant upper bound
$D(G) \le \frac{16}{5} r(G) \exp(G)$ of Guoqing Wang (`arXiv:2609.29878`, Section 6), together with
the conditional bridge reducing the global bound to the explicit Chebyshev $\psi$-function
inequality.

## Main declarations

* **Augmentation ideal & nilpotence**: `augmentationHom`, `augmentationHom_def`,
  `augmentationHom_single`, `augmentationHom_apply`, `augmentationIdeal`,
  `augmentationIdeal_def`, `mem_augmentationIdeal_iff`, `single_sub_one_mem_augmentationIdeal`,
  `augmentationIdeal_eq_span`, `augmentationIdeal_pow_davenportConstant_eq_bot`.
* **Character product injection**: `characterEvalAlgHom`, `characterEvalAlgHom_def`,
  `characterEvalAlgHom_single`, `characterProductAlgHom`, `characterProductAlgHom_def`,
  `characterProductAlgHom_apply`, `characterProductAlgHom_injective`, `natCard_characters_eq`,
  `card_rootsOfExponent_eq`, `character_apply_pow_exponent_eq_one`.
* **Probabilistic representation & contradiction**: `matchCount`, `matchCount_def`,
  `uniform_expectation_neg_matchCount`, `prob_matchCount_le_bound`,
  `exists_roots_all_matchCount_ge`, `not_isZeroSumFree_of_exists_matchCount_ge`.
* **Sylow–Hall splitting & conditional rank–exponent bound**: `exists_sylow_hall_splitting`,
  `davenportConstant_le_of_psi_bound`, `davenportConstant_le_of_psi_numerical_bound`.

## Source correspondence

Section `\label{sec:rank-exponent}` of `arXiv:2609.29878`:
* Augmentation ideal and `\label{ub:lem:nilpotence}` — `augmentationHom`, `augmentationIdeal`,
  `augmentationIdeal_pow_davenportConstant_eq_bot`.
* `\label{ub:lem:characters}` — `characterEvalAlgHom`, `characterProductAlgHom`,
  `characterProductAlgHom_injective`, `natCard_characters_eq`.
* Probabilistic representation, Sylow–Hall splitting, and conditional bound in
  `\label{thm:rank-exponent}` — `matchCount`, `uniform_expectation_neg_matchCount`,
  `prob_matchCount_le_bound`, `exists_roots_all_matchCount_ge`,
  `not_isZeroSumFree_of_exists_matchCount_ge`, `exists_sylow_hall_splitting`,
  `davenportConstant_le_of_psi_bound`, `davenportConstant_le_of_psi_numerical_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_29878

open AddCommGroup AddCommMonoid

/-! ### 1. Augmentation ideal and nilpotence lemma (`\label{ub:lem:nilpotence}`) -/

section Augmentation

variable (K A : Type*) [CommSemiring K] [AddCommMonoid A]

/-- The *augmentation homomorphism* $\varepsilon : K[A] \to_K K$ sending every basis element
`AddMonoidAlgebra.single a 1` to `1`. -/
noncomputable def augmentationHom : AddMonoidAlgebra K A →ₐ[K] K :=
  AddMonoidAlgebra.lift K K A (1 : Multiplicative A →* K)

/-- Definitional unfolding of `augmentationHom`. -/
theorem augmentationHom_def :
    augmentationHom K A = AddMonoidAlgebra.lift K K A (1 : Multiplicative A →* K) := by
  rw [augmentationHom]

/-- Evaluating `augmentationHom` at `AddMonoidAlgebra.single a r` gives `r`. -/
@[simp, grind =]
theorem augmentationHom_single (a : A) (r : K) :
    augmentationHom K A (AddMonoidAlgebra.single a r) = r := by
  rw [augmentationHom_def, AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

/-- Evaluating `augmentationHom K A` at `f : AddMonoidAlgebra K A` sums its coefficients. -/
theorem augmentationHom_apply (f : AddMonoidAlgebra K A) :
    augmentationHom K A f = f.coeff.sum fun _ b ↦ b := by
  rw [augmentationHom_def, AddMonoidAlgebra.lift_apply]
  simp

end Augmentation

section AugmentationIdeal

variable (K A : Type*) [CommRing K] [AddCommMonoid A]

/-- The *augmentation ideal* of the group algebra `AddMonoidAlgebra K A`, defined as the kernel of
the augmentation homomorphism `augmentationHom K A`. -/
noncomputable def augmentationIdeal : Ideal (AddMonoidAlgebra K A) :=
  RingHom.ker (augmentationHom K A).toRingHom

/-- Definitional unfolding of `augmentationIdeal`. -/
theorem augmentationIdeal_def :
    augmentationIdeal K A = RingHom.ker (augmentationHom K A).toRingHom := by
  rw [augmentationIdeal]

variable {K A}

/-- Membership in the augmentation ideal means having augmentation zero. -/
@[simp, grind =]
theorem mem_augmentationIdeal_iff {f : AddMonoidAlgebra K A} :
    f ∈ augmentationIdeal K A ↔ augmentationHom K A f = 0 :=
  RingHom.mem_ker

/-- Every difference `AddMonoidAlgebra.single a 1 - 1` lies in the augmentation ideal. -/
theorem single_sub_one_mem_augmentationIdeal (a : A) :
    AddMonoidAlgebra.single a (1 : K) - 1 ∈ augmentationIdeal K A := by
  simp

variable (K A)

/-- The augmentation ideal of `AddMonoidAlgebra K A` is spanned by
`{single a 1 - 1 | a : A}`. -/
theorem augmentationIdeal_eq_span :
    augmentationIdeal K A =
      Ideal.span (Set.range fun a : A ↦ AddMonoidAlgebra.single a (1 : K) - 1) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro f hf
    rw [mem_augmentationIdeal_iff] at hf
    have hsum : f.coeff.sum (fun a b ↦ AddMonoidAlgebra.single a b) = f :=
      AddMonoidAlgebra.sum_coeff_single f
    have haug : f.coeff.sum (fun _ b ↦ b) = 0 := by simpa [augmentationHom_apply] using hf
    have hdiff :
        f = f.coeff.sum fun a b ↦
          AddMonoidAlgebra.single (0 : A) b * (AddMonoidAlgebra.single a (1 : K) - 1) := by
      have hterm : ∀ a b,
          AddMonoidAlgebra.single (0 : A) b * (AddMonoidAlgebra.single a (1 : K) - 1) =
            AddMonoidAlgebra.single a b - AddMonoidAlgebra.single (0 : A) b := fun a b ↦ by
        rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      simp_rw [hterm, Finsupp.sum, Finset.sum_sub_distrib]
      have hsum0 : (∑ a ∈ f.coeff.support, AddMonoidAlgebra.single (0 : A) (f.coeff a)) =
          AddMonoidAlgebra.single (0 : A) (f.coeff.sum fun _ b ↦ b) := by
        exact (map_sum (AddMonoidAlgebra.singleAddHom (0 : A) : K →+ AddMonoidAlgebra K A)
          f.coeff f.coeff.support).symm
      rw [← Finsupp.sum, hsum, hsum0, haug, AddMonoidAlgebra.single_zero, sub_zero]
    rw [hdiff, Finsupp.sum]
    refine Ideal.sum_mem _ fun a _ ↦ Ideal.mul_mem_left _ _ ?_
    exact Ideal.subset_span ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact single_sub_one_mem_augmentationIdeal a

end AugmentationIdeal

private lemma prod_single_one_aux {ι A K : Type*} [AddCommMonoid A] [CommSemiring K]
    (s : Finset ι) (f : ι → A) :
    (∏ i ∈ s, AddMonoidAlgebra.single (f i) (1 : K)) =
      AddMonoidAlgebra.single (∑ i ∈ s, f i) (1 : K) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul,
      Finset.sum_insert ha]

private lemma prod_single_sub_one_eq_zero_pi_zmod {p : ℕ} (hp : p.Prime)
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (K : Type*) [Field K] [CharP K p]
    (g : Fin (1 + ∑ i : ι, (p ^ e i - 1)) → ∀ i : ι, ZMod (p ^ e i)) :
    (∏ t : Fin (1 + ∑ i : ι, (p ^ e i - 1)),
      (AddMonoidAlgebra.single (g t) (1 : K) - 1)) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : ∀ i : ι, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  have : CharP (AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i))) p :=
    charP_of_injective_algebraMap AddMonoidAlgebra.single_right_injective p
  let u : ι → AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i)) :=
    fun i ↦ AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ e i))) (1 : K) - 1
  have hu_pow (i : ι) {m : ℕ} (hm : p ^ e i ≤ m) : u i ^ m = 0 := by
    have hpe : u i ^ p ^ e i = 0 := by
      rw [sub_pow_char_pow, one_pow, AddMonoidAlgebra.single_pow, one_pow]
      have h0 : (p ^ e i) • (Pi.single i 1 : ∀ j : ι, ZMod (p ^ e j)) = 0 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [nsmul_eq_mul]
        · simp [hji]
      rw [h0, ← AddMonoidAlgebra.one_def, sub_self]
    rw [← Nat.add_sub_of_le hm, pow_add, hpe, zero_mul]
  let ev : MvPolynomial ι K →+* AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i)) :=
    MvPolynomial.eval₂Hom (algebraMap K (AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i)))) u
  let P : (∀ i : ι, ZMod (p ^ e i)) → MvPolynomial ι K :=
    fun x ↦ ∏ i : ι, (1 + MvPolynomial.X i) ^ (x i).val - 1
  have hP_supp (x : ∀ i : ι, ZMod (p ^ e i)) {d : ι →₀ ℕ} (hd : d ∈ (P x).support) :
      1 ≤ ∑ i : ι, d i := by
    have hc0 : (P x).coeff 0 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]; simp [P]
    have hd0 : d ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.mp hd (h ▸ hc0)
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! hall; exact hd0 (Finsupp.ext hall)
    exact (Nat.pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hP_ev (x : ∀ i : ι, ZMod (p ^ e i)) :
      ev (P x) = AddMonoidAlgebra.single x (1 : K) - 1 := by
    simp only [ev, P, u, map_sub, map_one, map_prod, map_pow, map_add, MvPolynomial.eval₂Hom_X',
      add_sub_cancel]
    simp_rw [AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    rw [prod_single_one_aux]
    congr 1
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdeg (s : Finset (Fin (1 + ∑ i : ι, (p ^ e i - 1)))) :
      ∀ d ∈ (∏ t ∈ s, P (g t)).support, s.card ≤ ∑ i : ι, d i := by
    induction s using Finset.induction with
    | empty => intro d _; exact Nat.zero_le _
    | insert a s ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      have h1 := hP_supp (g a) hd₁
      have h2 := ih d₂ hd₂
      rw [Finset.card_insert_of_notMem ha]
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      omega
  let Q : MvPolynomial ι K := ∏ t : Fin (1 + ∑ i : ι, (p ^ e i - 1)), P (g t)
  have hevQ : ev Q = 0 := by
    rw [Q.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hcard := hdeg Finset.univ d hd
    have hlt : ∑ i : ι, (p ^ e i - 1) < ∑ i : ι, d i := by
      have hc : (Finset.univ : Finset (Fin (1 + ∑ i : ι, (p ^ e i - 1)))).card =
          1 + ∑ i : ι, (p ^ e i - 1) := by simp
      change d ∈ Q.support at hd
      have hle := hdeg Finset.univ d hd
      rw [hc] at hle
      omega
    obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hlt
    have hle : p ^ e i ≤ d i := by have := pow_pos hp.pos (e i); omega
    rw [MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Finset.prod_eq_zero (Finset.mem_univ i) (hu_pow i hle), mul_zero]
  simpa [Q, map_prod, hP_ev] using hevQ

/-- **Nilpotence of the augmentation ideal over prime characteristic**: if $H$ is a finite
abelian $p$-group and $K$ is a field of characteristic $p$, then the $D(H)$-th power of the
augmentation ideal of $K[H]$ vanishes. -/
theorem augmentationIdeal_pow_davenportConstant_eq_bot {p : ℕ} (hp : p.Prime)
    {H : Type*} [AddCommGroup H] [Finite H] (hH : IsAddPGroup p H)
    (K : Type*) [Field K] [CharP K p] :
    (augmentationIdeal K H) ^ (davenportConstant H) = ⊥ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := IsAddPGroup.iff_card.mp hH
  obtain ⟨ι, q, e, _, hq, he, ⟨iso⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv H
  let _ := Fintype.ofFinite ι
  have hq_eq : ∀ i : ι, q i = p := fun i ↦ by
    have : ∀ i, NeZero (q i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
    have hcard : Nat.card H = ∏ j : ι, q j ^ e j := by
      rw [Nat.card_congr iso.toEquiv, Nat.card_pi]; simp
    have hdvd : q i ^ e i ∣ p ^ m := by
      rw [← hm, hcard]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hqp : q i ∣ p ^ m := (dvd_pow_self (q i) (he i).ne').trans hdvd
    exact (Nat.prime_dvd_prime_iff_eq (hq i) hp).mp ((hq i).dvd_of_dvd_pow hqp)
  have : ∀ i : ι, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  let iso' : H ≃+ ∀ i : ι, ZMod (p ^ e i) :=
    iso.trans (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by rw [hq_eq i])).toAddEquiv)
  have hD : davenportConstant H = 1 + ∑ i : ι, (p ^ e i - 1) := by
    rw [davenportConstant_congr iso', davenportConstant_pi_zmod_prime_pow hp e]
  let E : AddMonoidAlgebra K H ≃ₐ[K] AddMonoidAlgebra K (∀ i : ι, ZMod (p ^ e i)) :=
    AddMonoidAlgebra.domCongr K K iso'
  rw [augmentationIdeal_eq_span, Ideal.span, Submodule.span_pow, Ideal.span_eq_bot]
  rintro x hx
  rw [Set.mem_pow] at hx
  obtain ⟨f, rfl⟩ := hx
  let choose_h : Fin (davenportConstant H) → H := fun t ↦ (f t).2.choose
  have hf_eq : ∀ t, (f t : AddMonoidAlgebra K H) =
      AddMonoidAlgebra.single (choose_h t) (1 : K) - 1 := fun t ↦ (f t).2.choose_spec.symm
  have hlist :
      (List.ofFn fun i : Fin (davenportConstant H) ↦ (f i : AddMonoidAlgebra K H)).prod =
        ∏ t : Fin (davenportConstant H), (AddMonoidAlgebra.single (choose_h t) (1 : K) - 1) := by
    rw [List.prod_ofFn]
    exact Finset.prod_congr rfl fun t _ ↦ hf_eq t
  rw [hlist]
  apply E.injective
  rw [map_zero, map_prod]
  simp_rw [map_sub, map_one, E, AddMonoidAlgebra.domCongr_single]
  let g : Fin (1 + ∑ i : ι, (p ^ e i - 1)) → ∀ i : ι, ZMod (p ^ e i) :=
    fun t ↦ iso' (choose_h (Fin.cast hD.symm t))
  have hcast :
      (∏ t : Fin (davenportConstant H), (AddMonoidAlgebra.single (iso' (choose_h t)) (1 : K) - 1)) =
        ∏ t : Fin (1 + ∑ i : ι, (p ^ e i - 1)),
          (AddMonoidAlgebra.single (g t) (1 : K) - 1) := by
    refine Fintype.prod_equiv (Fin.castOrderIso hD).toEquiv _ _ fun t ↦ ?_
    simp [g]
  rw [hcast]
  exact prod_single_sub_one_eq_zero_pi_zmod hp e K g

/-! ### 2. Character product injection -/

section CharacterCounts

variable (p : ℕ) [Fact p.Prime]

private lemma neZero_natCast_algebraicClosure (n : ℕ) (hp : ¬ p ∣ n) :
    NeZero (n : AlgebraicClosure (ZMod p)) := by
  refine ⟨fun h0 ↦ hp ?_⟩
  have hz : ((n : ℕ) : ZMod p) = 0 := by
    apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
    simpa using h0
  exact (ZMod.natCast_eq_zero_iff n p).mp hz

variable (A : Type*) [AddCommGroup A]

/-- **Cardinality of the character group over $\overline{\mathbb{F}_p}$**: when `¬ p ∣ Nat.card A`,
the group of characters `Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ` has cardinality
`Nat.card A`. -/
theorem natCard_characters_eq [Finite A] (hpA : ¬ p ∣ Nat.card A) :
    Nat.card (Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ) = Nat.card A := by
  have hexp : ¬ p ∣ AddMonoid.exponent A := fun hdvd ↦
    hpA (hdvd.trans AddGroup.exponent_dvd_nat_card)
  have : NeZero ((Monoid.exponent (Multiplicative A) : ℕ) : AlgebraicClosure (ZMod p)) := by
    simpa [Monoid.exponent_multiplicative] using
      neZero_natCast_algebraicClosure p (AddMonoid.exponent A) hexp
  have : HasEnoughRootsOfUnity (AlgebraicClosure (ZMod p)) (Monoid.exponent (Multiplicative A)) :=
    inferInstance
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  exact Nat.card_congr Multiplicative.toAdd

/-- The group of `AddMonoid.exponent A`-th roots of unity in `(AlgebraicClosure (ZMod p))ˣ`
has cardinality `AddMonoid.exponent A` whenever `¬ p ∣ Nat.card A`. -/
theorem card_rootsOfExponent_eq [Finite A] (hpA : ¬ p ∣ Nat.card A) :
    Nat.card {ξ : (AlgebraicClosure (ZMod p))ˣ // ξ ^ AddMonoid.exponent A = 1} =
      AddMonoid.exponent A := by
  have hexp : ¬ p ∣ AddMonoid.exponent A := fun hdvd ↦
    hpA (hdvd.trans AddGroup.exponent_dvd_nat_card)
  have : NeZero (AddMonoid.exponent A) := inferInstance
  have : NeZero ((AddMonoid.exponent A : ℕ) : AlgebraicClosure (ZMod p)) :=
    neZero_natCast_algebraicClosure p (AddMonoid.exponent A) hexp
  have : HasEnoughRootsOfUnity (AlgebraicClosure (ZMod p)) (AddMonoid.exponent A) :=
    inferInstance
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure (ZMod p))
    (AddMonoid.exponent A)

/-- Every character value `χ (Multiplicative.ofAdd a)` satisfies `ξ ^ AddMonoid.exponent A = 1`. -/
theorem character_apply_pow_exponent_eq_one (χ : Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ)
    (a : A) :
    χ (Multiplicative.ofAdd a) ^ AddMonoid.exponent A = 1 := by
  rw [← map_pow, ← ofAdd_nsmul, AddMonoid.exponent_nsmul_eq_zero, ofAdd_zero, map_one]

end CharacterCounts

section Characters

variable (p : ℕ) [Fact p.Prime] (H A : Type*) [AddCommGroup H] [AddCommGroup A]

/-- For a character `χ : Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ`, the algebra
homomorphism `K[H × A] →ₐ[K] K[H]` sending `single (h, a) 1` to `χ (Multiplicative.ofAdd a) •
single h 1`. -/
noncomputable def characterEvalAlgHom
    (χ : Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ) :
    AddMonoidAlgebra (AlgebraicClosure (ZMod p)) (H × A) →ₐ[AlgebraicClosure (ZMod p)]
      AddMonoidAlgebra (AlgebraicClosure (ZMod p)) H :=
  let φ : Multiplicative (H × A) →* AddMonoidAlgebra (AlgebraicClosure (ZMod p)) H :=
    { toFun := fun ha ↦
        ((χ (Multiplicative.ofAdd ha.toAdd.2) : (AlgebraicClosure (ZMod p))ˣ) :
          AlgebraicClosure (ZMod p)) • AddMonoidAlgebra.single ha.toAdd.1 1
      map_one' := by
        simp [AddMonoidAlgebra.one_def]
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul, Units.val_mul]
        rw [smul_mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul] }
  AddMonoidAlgebra.lift (AlgebraicClosure (ZMod p))
    (AddMonoidAlgebra (AlgebraicClosure (ZMod p)) H) (H × A) φ

/-- Definitional unfolding of `characterEvalAlgHom`. -/
theorem characterEvalAlgHom_def
    (χ : Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ) :
    characterEvalAlgHom p H A χ =
      AddMonoidAlgebra.lift (AlgebraicClosure (ZMod p))
        (AddMonoidAlgebra (AlgebraicClosure (ZMod p)) H) (H × A)
        { toFun := fun ha ↦
            ((χ (Multiplicative.ofAdd ha.toAdd.2) : (AlgebraicClosure (ZMod p))ˣ) :
              AlgebraicClosure (ZMod p)) • AddMonoidAlgebra.single ha.toAdd.1 1
          map_one' := by simp [AddMonoidAlgebra.one_def]
          map_mul' := fun x y ↦ by
            simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul, Units.val_mul]
            rw [smul_mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul] } := by
  rw [characterEvalAlgHom]

/-- Evaluation of `characterEvalAlgHom` on a monomial `AddMonoidAlgebra.single (h, a) r`. -/
@[simp, grind =]
theorem characterEvalAlgHom_single
    (χ : Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ)
    (h : H) (a : A) (r : AlgebraicClosure (ZMod p)) :
    characterEvalAlgHom p H A χ (AddMonoidAlgebra.single (h, a) r) =
      (r * (χ (Multiplicative.ofAdd a) : AlgebraicClosure (ZMod p))) •
        AddMonoidAlgebra.single h 1 := by
  rw [characterEvalAlgHom_def, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [smul_smul]

/-- The product character homomorphism `K[H × A] →ₐ[K] (χ : widehat A) → K[H]` packaging
`characterEvalAlgHom p H A χ` across all characters `χ`. -/
noncomputable def characterProductAlgHom :
    AddMonoidAlgebra (AlgebraicClosure (ZMod p)) (H × A) →ₐ[AlgebraicClosure (ZMod p)]
      (Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ) →
        AddMonoidAlgebra (AlgebraicClosure (ZMod p)) H :=
  AlgHom.pi (characterEvalAlgHom p H A)

/-- Definitional unfolding of `characterProductAlgHom`. -/
theorem characterProductAlgHom_def :
    characterProductAlgHom p H A = AlgHom.pi (characterEvalAlgHom p H A) := by
  rw [characterProductAlgHom]

/-- Coordinatewise evaluation of `characterProductAlgHom`. -/
@[simp, grind =]
theorem characterProductAlgHom_apply
    (F : AddMonoidAlgebra (AlgebraicClosure (ZMod p)) (H × A))
    (χ : Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ) :
    characterProductAlgHom p H A F χ = characterEvalAlgHom p H A χ F := by
  rw [characterProductAlgHom_def, AlgHom.pi_apply]

/-- **Character product injection**: for any finite additive abelian groups $H$ and $A$ with
$p \nmid |A|$, the product character map
`characterProductAlgHom p H A : K[H × A] →ₐ[K] (Multiplicative A →* Kˣ) → K[H]` over
`K = AlgebraicClosure (ZMod p)` is injective. -/
theorem characterProductAlgHom_injective [Finite H] [Finite A] (hpA : ¬ p ∣ Nat.card A) :
    Function.Injective (characterProductAlgHom p H A) := by
  classical
  let K := AlgebraicClosure (ZMod p)
  have hexp : ¬ p ∣ AddMonoid.exponent A := fun hdvd ↦
    hpA (hdvd.trans AddGroup.exponent_dvd_nat_card)
  have : NeZero ((Monoid.exponent (Multiplicative A) : ℕ) : K) := by
    simpa [Monoid.exponent_multiplicative] using
      neZero_natCast_algebraicClosure p (AddMonoid.exponent A) hexp
  have : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative A)) := inferInstance
  have : NeZero (Nat.card A : K) := neZero_natCast_algebraicClosure p (Nat.card A) hpA
  have hcard_ne : (Nat.card (Multiplicative A) : K) ≠ 0 := by
    rw [Nat.card_congr Multiplicative.toAdd]
    exact NeZero.ne _
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite H
  rw [injective_iff_map_eq_zero]
  intro F hF
  ext ⟨h₀, a₀⟩
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hchi : ∀ χ : Multiplicative A →* Kˣ,
      (∑ a : A, F.coeff (h₀, a) * (χ (Multiplicative.ofAdd a) : K)) = 0 := by
    intro χ
    have hFχ := congrArg (fun m ↦ (m χ).coeff h₀) hF
    simp only [characterProductAlgHom_apply, Pi.zero_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hFχ
    have hdecomp : F = ∑ p ∈ F.coeff.support, AddMonoidAlgebra.single p (F.coeff p) := by
      simpa [Finsupp.sum] using (AddMonoidAlgebra.sum_coeff_single F).symm
    have hlin : characterEvalAlgHom p H A χ F =
        ∑ p ∈ F.coeff.support,
          (F.coeff p * (χ (Multiplicative.ofAdd p.2) : K)) •
            AddMonoidAlgebra.single p.1 (1 : K) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ⟨h, a⟩ _ ↦ ?_
      exact characterEvalAlgHom_single p H A χ h a (F.coeff (h, a))
    rw [hlin] at hFχ
    have hFχ' : (∑ p ∈ F.coeff.support,
        (F.coeff p * (χ (Multiplicative.ofAdd p.2) : K)) *
          if p.1 = h₀ then 1 else 0) = 0 := by
      have hcoef : (∑ x ∈ F.coeff.support,
          ((F.coeff x * ↑(χ (Multiplicative.ofAdd x.2))) •
            AddMonoidAlgebra.single x.1 (1 : K))).coeff h₀ = 0 := by
        simpa using hFχ
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoef
      have hterm : ∀ x ∈ F.coeff.support,
          ((F.coeff x * ↑(χ (Multiplicative.ofAdd x.2))) •
            AddMonoidAlgebra.single x.1 (1 : K)).coeff h₀ =
            F.coeff x * ↑(χ (Multiplicative.ofAdd x.2)) * if x.1 = h₀ then 1 else 0 := by
        intro x _
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite]
      rw [← Finset.sum_congr rfl hterm]
      exact hcoef
    have hsupp :
        (∑ p ∈ F.coeff.support,
          (F.coeff p * (χ (Multiplicative.ofAdd p.2) : K)) * if p.1 = h₀ then 1 else 0) =
        ∑ a : A, F.coeff (h₀, a) * (χ (Multiplicative.ofAdd a) : K) := by
      calc (∑ p ∈ F.coeff.support,
            (F.coeff p * (χ (Multiplicative.ofAdd p.2) : K)) * if p.1 = h₀ then 1 else 0)
        _ = ∑ p : H × A,
              (F.coeff p * (χ (Multiplicative.ofAdd p.2) : K)) *
                if p.1 = h₀ then 1 else 0 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
            have h0 : F.coeff p = 0 := Finsupp.notMem_support_iff.mp hp
            simp [h0]
        _ = ∑ h : H, ∑ a : A,
              (F.coeff (h, a) * (χ (Multiplicative.ofAdd a) : K)) *
                if h = h₀ then 1 else 0 := Fintype.sum_prod_type _
        _ = ∑ a : A, F.coeff (h₀, a) * (χ (Multiplicative.ofAdd a) : K) := by
            rw [Finset.sum_eq_single h₀]
            · simp
            · intro h _ hh; simp [hh]
            · intro h; exact absurd (Finset.mem_univ h₀) h
    rw [← hsupp]
    exact hFχ'
  have hsum : (∑ χ : Multiplicative A →* Kˣ,
      ((χ (Multiplicative.ofAdd a₀))⁻¹ : Kˣ) •
        ∑ a : A, F.coeff (h₀, a) * (χ (Multiplicative.ofAdd a) : K)) = 0 :=
    Finset.sum_eq_zero fun χ _ ↦ by rw [hchi χ, smul_zero]
  have horth : (∑ χ : Multiplicative A →* Kˣ,
      ((χ (Multiplicative.ofAdd a₀))⁻¹ : Kˣ) •
        ∑ a : A, F.coeff (h₀, a) * (χ (Multiplicative.ofAdd a) : K)) =
      (Nat.card (Multiplicative A) : K) * F.coeff (h₀, a₀) := by
    simp_rw [Finset.smul_sum, Units.smul_def, smul_eq_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ a : A,
        (∑ χ : Multiplicative A →* Kˣ,
          (((χ (Multiplicative.ofAdd a₀))⁻¹ : Kˣ) : K) *
            (F.coeff (h₀, a) * (χ (Multiplicative.ofAdd a) : K))) =
          if a = a₀ then (Nat.card (Multiplicative A) : K) * F.coeff (h₀, a₀) else 0 := by
      intro a
      have hpull : ∀ χ : Multiplicative A →* Kˣ,
          (((χ (Multiplicative.ofAdd a₀))⁻¹ : Kˣ) : K) *
            (F.coeff (h₀, a) * (χ (Multiplicative.ofAdd a) : K)) =
            F.coeff (h₀, a) *
              ((((χ (Multiplicative.ofAdd a₀))⁻¹ : Kˣ) : K) *
                (χ (Multiplicative.ofAdd a) : K)) := fun χ ↦ by ring
      simp_rw [hpull, ← Finset.mul_sum,
        CommGroup.sum_inv_mul_monoidHom_apply_eq_ite
          (Multiplicative.ofAdd a₀) (Multiplicative.ofAdd a),
        EmbeddingLike.apply_eq_iff_eq]
      split_ifs with ha
      · subst ha; rw [mul_comm]
      · rw [mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [horth] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hcard_ne

end Characters

/-! ### 3. Probabilistic representation and group-algebra contradiction core -/

section Probability

/-- The number of indices `i : Fin L` where `ξ i = α i`. -/
def matchCount {Ω : Type*} [DecidableEq Ω] {L : ℕ} (ξ α : Fin L → Ω) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ ξ i = α i).card

/-- Definitional unfolding of `matchCount`. -/
theorem matchCount_def {Ω : Type*} [DecidableEq Ω] {L : ℕ} (ξ α : Fin L → Ω) :
    matchCount ξ α = (Finset.univ.filter fun i : Fin L ↦ ξ i = α i).card := by
  rw [matchCount]

/-- Exact finite-uniform expectation identity: for `1 < c`, `u = 1 - 1 / c`, and a nonempty
finite sample space `Ω` of cardinality `Q`,
$$Q^{-L} \sum_{\xi \in \Omega^L} c^{-\mathrm{matchCount}(\xi, \alpha)} = (1 - u / Q)^L.$$ -/
theorem uniform_expectation_neg_matchCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 0 < Fintype.card Ω) (L : ℕ) (α : Fin L → Ω) {c : ℝ} (hc : 1 < c) :
    ((Fintype.card Ω : ℝ) ^ L)⁻¹ *
      ∑ ξ : Fin L → Ω, c ^ (-(matchCount ξ α : ℤ)) =
        (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L := by
  have hc0 : c ≠ 0 := by linarith
  have hQ0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ.ne'
  have hfactor : ∀ ξ : Fin L → Ω,
      c ^ (-(matchCount ξ α : ℤ)) =
        ∏ i : Fin L, (if ξ i = α i then c⁻¹ else (1 : ℝ)) := by
    intro ξ
    have hneg : c ^ (-(matchCount ξ α : ℤ)) = (c⁻¹) ^ (matchCount ξ α) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hneg, matchCount_def]
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (Finset.univ : Finset (Fin L)) (fun i ↦ ξ i = α i)
      (fun i ↦ if ξ i = α i then c⁻¹ else (1 : ℝ))
    have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ ξ i = α i),
        if ξ i = α i then c⁻¹ else (1 : ℝ)) =
        (c⁻¹) ^ (Finset.univ.filter fun i : Fin L ↦ ξ i = α i).card := by
      have hcongr : ∀ i ∈ Finset.univ.filter (fun i ↦ ξ i = α i),
          (if ξ i = α i then c⁻¹ else (1 : ℝ)) = c⁻¹ := fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl hcongr]
      simp
    have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ ξ i = α i),
        if ξ i = α i then c⁻¹ else (1 : ℝ)) = 1 := by
      have hcongr : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ ξ i = α i),
          (if ξ i = α i then c⁻¹ else (1 : ℝ)) = (1 : ℝ) := fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl hcongr]
      simp
    rw [← hsplit, h1, h2, mul_one]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (i : Fin L) (ω : Ω) ↦ if ω = α i then c⁻¹ else (1 : ℝ))]
  have hcoord : ∀ i : Fin L,
      (∑ ω : Ω, if ω = α i then c⁻¹ else (1 : ℝ)) =
        (Fintype.card Ω : ℝ) * (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) := by
    intro i
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset Ω) (fun ω ↦ ω = α i)
      (fun ω ↦ if ω = α i then c⁻¹ else (1 : ℝ))
    have hflt1 : Finset.univ.filter (fun ω : Ω ↦ ω = α i) = {α i} := by
      ext ω; simp
    have hflt2 : (Finset.univ.filter (fun ω : Ω ↦ ¬ ω = α i)).card = Fintype.card Ω - 1 := by
      have hcard := (Finset.univ : Finset Ω).card_filter_add_card_filter_not (fun ω ↦ ω = α i)
      rw [Finset.card_univ, hflt1, Finset.card_singleton] at hcard
      omega
    have hs1 : (∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ω = α i),
        if ω = α i then c⁻¹ else (1 : ℝ)) = c⁻¹ := by
      rw [hflt1, Finset.sum_singleton]
      simp
    have hs2 : (∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ¬ ω = α i),
        if ω = α i then c⁻¹ else (1 : ℝ)) = (Fintype.card Ω : ℝ) - 1 := by
      have hcongr : ∀ ω ∈ Finset.univ.filter (fun ω : Ω ↦ ¬ ω = α i),
          (if ω = α i then c⁻¹ else (1 : ℝ)) = (1 : ℝ) := fun ω hω ↦ by
        simp [(Finset.mem_filter.mp hω).2]
      rw [Finset.sum_congr rfl hcongr]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hflt2]
      rw [Nat.cast_sub (Nat.succ_le_of_lt hΩ), Nat.cast_one]
    rw [← hsplit, hs1, hs2]
    field_simp
    ring
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero L hQ0), one_mul]

/-- Exponential Markov tail bound on the number of matches:
$$|\{\xi \in \Omega^L : \mathrm{matchCount}(\xi, \alpha) \le d_H\}| / Q^L
  \le \exp\bigl(d_H \log c - (1 - 1/c) L / Q\bigr).$$ -/
theorem prob_matchCount_le_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 0 < Fintype.card Ω) (L dH : ℕ) (α : Fin L → Ω) {c : ℝ} (hc : 1 < c) :
    ((Finset.univ.filter fun ξ : Fin L → Ω ↦ matchCount ξ α ≤ dH).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ L ≤
      Real.exp ((dH : ℝ) * Real.log c - (1 - 1 / c) * (L : ℝ) / (Fintype.card Ω : ℝ)) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hQ0 : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  have hQpow_pos : 0 < (Fintype.card Ω : ℝ) ^ L := pow_pos hQ0 L
  let S : Finset (Fin L → Ω) := Finset.univ.filter fun ξ ↦ matchCount ξ α ≤ dH
  have hmarkov : (S.card : ℝ) * c ^ (-(dH : ℤ)) ≤ ∑ ξ : Fin L → Ω, c ^ (-(matchCount ξ α : ℤ)) := by
    calc (S.card : ℝ) * c ^ (-(dH : ℤ))
      _ = ∑ _ξ ∈ S, c ^ (-(dH : ℤ)) := by simp
      _ ≤ ∑ ξ ∈ S, c ^ (-(matchCount ξ α : ℤ)) := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          have hle : matchCount ξ α ≤ dH := (Finset.mem_filter.mp hξ).2
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          refine inv_anti₀ (pow_pos hc0 _) (pow_le_pow_right₀ hc.le hle)
      _ ≤ ∑ ξ : Fin L → Ω, c ^ (-(matchCount ξ α : ℤ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun ξ ↦ zpow_nonneg hc0.le _
  have hexp_bound :
      (S.card : ℝ) / (Fintype.card Ω : ℝ) ^ L ≤
        c ^ dH * (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L := by
    have hmul : (S.card : ℝ) / (Fintype.card Ω : ℝ) ^ L * c ^ (-(dH : ℤ)) ≤
        (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L := by
      calc (S.card : ℝ) / (Fintype.card Ω : ℝ) ^ L * c ^ (-(dH : ℤ))
        _ = ((Fintype.card Ω : ℝ) ^ L)⁻¹ * ((S.card : ℝ) * c ^ (-(dH : ℤ))) := by ring
        _ ≤ ((Fintype.card Ω : ℝ) ^ L)⁻¹ * ∑ ξ : Fin L → Ω, c ^ (-(matchCount ξ α : ℤ)) :=
            mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hQpow_pos.le)
        _ = (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L :=
            uniform_expectation_neg_matchCount hΩ L α hc
    have hc_pow_pos : (0 : ℝ) < c ^ dH := pow_pos hc0 dH
    calc (S.card : ℝ) / (Fintype.card Ω : ℝ) ^ L
      _ = ((S.card : ℝ) / (Fintype.card Ω : ℝ) ^ L * c ^ (-(dH : ℤ))) * c ^ dH := by
          rw [zpow_neg, zpow_natCast]; field_simp
      _ ≤ (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L * c ^ dH :=
          mul_le_mul_of_nonneg_right hmul hc_pow_pos.le
      _ = c ^ dH * (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L := mul_comm _ _
  have h1x_nonneg : 0 ≤ 1 - (1 - 1 / c) / (Fintype.card Ω : ℝ) := by
    have hu_le : (1 - 1 / c) / (Fintype.card Ω : ℝ) ≤ 1 := by
      have hu1 : 1 - 1 / c ≤ 1 := by
        have hinv_nn : 0 ≤ 1 / c := by positivity
        linarith
      have hQ1 : 1 ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
      exact (div_le_one hQ0).mpr (hu1.trans hQ1)
    linarith
  have h1x_exp : (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L ≤
      Real.exp (-(1 - 1 / c) * (L : ℝ) / (Fintype.card Ω : ℝ)) := by
    calc (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L
      _ ≤ (Real.exp (-((1 - 1 / c) / (Fintype.card Ω : ℝ)))) ^ L :=
          pow_le_pow_left₀ h1x_nonneg (Real.one_sub_le_exp_neg _) L
      _ = Real.exp ((L : ℝ) * (-((1 - 1 / c) / (Fintype.card Ω : ℝ)))) :=
          (Real.exp_nat_mul _ L).symm
      _ = Real.exp (-(1 - 1 / c) * (L : ℝ) / (Fintype.card Ω : ℝ)) := by
          congr 1; ring
  have hc_exp : c ^ dH = Real.exp ((dH : ℝ) * Real.log c) := by
    rw [← Real.exp_log hc0, ← Real.exp_nat_mul, Real.exp_log hc0]
  calc (S.card : ℝ) / (Fintype.card Ω : ℝ) ^ L
    _ ≤ c ^ dH * (1 - (1 - 1 / c) / (Fintype.card Ω : ℝ)) ^ L := hexp_bound
    _ ≤ Real.exp ((dH : ℝ) * Real.log c) *
          Real.exp (-(1 - 1 / c) * (L : ℝ) / (Fintype.card Ω : ℝ)) := by
        rw [← hc_exp]
        exact mul_le_mul_of_nonneg_left h1x_exp (pow_pos hc0 dH).le
    _ = Real.exp ((dH : ℝ) * Real.log c - (1 - 1 / c) * (L : ℝ) / (Fintype.card Ω : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Union-bound existence of a good root tuple**: whenever
`|A| * exp(dH * log c - (1 - 1 / c) * L / Q) < 1`, there exists `ξ : Fin L → Ω` matching
every character `χ : Multiplicative A →* Kˣ` at least `dH + 1` times. -/
theorem exists_roots_all_matchCount_ge {p : ℕ} [Fact p.Prime]
    {A : Type*} [AddCommGroup A] [Finite A] (hpA : ¬ p ∣ Nat.card A)
    {L dH : ℕ} (a : Fin L → A) {c : ℝ} (hc : 1 < c)
    (hbound : (Nat.card A : ℝ) *
      Real.exp ((dH : ℝ) * Real.log c -
        (1 - 1 / c) * (L : ℝ) / (AddMonoid.exponent A : ℝ)) < 1) :
    ∃ ξ : Fin L → {ζ : (AlgebraicClosure (ZMod p))ˣ // ζ ^ AddMonoid.exponent A = 1},
      ∀ χ : Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ,
        dH + 1 ≤
          Nat.card {i : Fin L //
            ((ξ i).1 : AlgebraicClosure (ZMod p)) =
              (χ (Multiplicative.ofAdd (a i)) : AlgebraicClosure (ZMod p))} := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let Q := AddMonoid.exponent A
  let Ω := {ζ : Kˣ // ζ ^ Q = 1}
  have : Finite Ω := by
    have : NeZero Q := inferInstance
    let f : Ω → rootsOfUnity Q K := fun ζ ↦ ⟨ζ.1, ζ.2⟩
    have hf : Function.Injective f := fun x y h ↦ Subtype.ext (congrArg Subtype.val h)
    exact Finite.of_injective f hf
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hΩcard : Fintype.card Ω = Q := by
    rw [← Nat.card_eq_fintype_card]
    exact card_rootsOfExponent_eq p A hpA
  have hΩpos : 0 < Fintype.card Ω := by
    rw [hΩcard]
    exact NeZero.pos Q
  have hQpow_pos : 0 < (Fintype.card Ω : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr hΩpos) L
  let bad : (Multiplicative A →* Kˣ) → Finset (Fin L → Ω) := fun χ ↦
    Finset.univ.filter fun ξ ↦
      matchCount ξ (fun i ↦ ⟨χ (Multiplicative.ofAdd (a i)),
        character_apply_pow_exponent_eq_one p A χ (a i)⟩) ≤ dH
  have hbad_card : ∀ χ : Multiplicative A →* Kˣ,
      ((bad χ).card : ℝ) / (Fintype.card Ω : ℝ) ^ L ≤
        Real.exp ((dH : ℝ) * Real.log c - (1 - 1 / c) * (L : ℝ) / (Q : ℝ)) := by
    intro χ
    simpa [hΩcard] using prob_matchCount_le_bound hΩpos L dH
      (fun i ↦ ⟨χ (Multiplicative.ofAdd (a i)), character_apply_pow_exponent_eq_one p A χ (a i)⟩)
      hc
  have hcard_dual : Fintype.card (Multiplicative A →* Kˣ) = Nat.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_characters_eq p A hpA
  have hunion_lt : ((Finset.univ.biUnion bad).card : ℝ) < (Fintype.card Ω : ℝ) ^ L := by
    have hdiv_lt : ((Finset.univ.biUnion bad).card : ℝ) / (Fintype.card Ω : ℝ) ^ L < 1 := by
      calc ((Finset.univ.biUnion bad).card : ℝ) / (Fintype.card Ω : ℝ) ^ L
        _ ≤ (∑ χ : Multiplicative A →* Kˣ, ((bad χ).card : ℝ)) / (Fintype.card Ω : ℝ) ^ L := by
            gcongr
            exact_mod_cast Finset.card_biUnion_le
        _ = ∑ χ : Multiplicative A →* Kˣ, ((bad χ).card : ℝ) / (Fintype.card Ω : ℝ) ^ L := by
            rw [Finset.sum_div]
        _ ≤ ∑ _χ : Multiplicative A →* Kˣ,
              Real.exp ((dH : ℝ) * Real.log c - (1 - 1 / c) * (L : ℝ) / (Q : ℝ)) :=
            Finset.sum_le_sum fun χ _ ↦ hbad_card χ
        _ = (Nat.card A : ℝ) *
              Real.exp ((dH : ℝ) * Real.log c - (1 - 1 / c) * (L : ℝ) / (Q : ℝ)) := by
            simp [hcard_dual]
        _ < 1 := hbound
    exact (div_lt_one hQpow_pos).mp hdiv_lt
  have hne : (Finset.univ \ Finset.univ.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin L → Ω)) ⊆ Finset.univ.biUnion bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : Fintype.card (Fin L → Ω) ≤ (Finset.univ.biUnion bad).card := by
      simpa [Finset.card_univ] using Finset.card_le_card hsub
    have hleR : (Fintype.card Ω : ℝ) ^ L ≤ ((Finset.univ.biUnion bad).card : ℝ) := by
      have : (Fintype.card (Fin L → Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ L := by
        simp [Fintype.card_fin]
      rw [← this]
      exact_mod_cast hle
    exact hunion_lt.not_ge hleR
  obtain ⟨ξ, hξ⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hξ
  refine ⟨ξ, fun χ ↦ ?_⟩
  have hnot : ξ ∉ bad χ := fun hm ↦ hξ.2 ⟨χ, Finset.mem_univ χ, hm⟩
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
  have hfilter : Nat.card {i : Fin L //
        ((ξ i).1 : K) = (χ (Multiplicative.ofAdd (a i)) : K)} =
      (Finset.univ.filter fun i : Fin L ↦
        ξ i = ⟨χ (Multiplicative.ofAdd (a i)),
          character_apply_pow_exponent_eq_one p A χ (a i)⟩).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ Subtype.ext (Units.ext h), fun h ↦ congrArg (fun x : Ω ↦ ((x.1 : Kˣ) : K)) h⟩
  rw [hfilter]
  exact Nat.succ_le_of_lt hnot

private lemma prod_single_sub_const_eq_sum_powerset {G K : Type*} [AddCommMonoid G] [CommRing K]
    (L : ℕ) (g : Fin L → G) (ξ : Fin L → K) :
    (∏ i : Fin L, (AddMonoidAlgebra.single (g i) (1 : K) - algebraMap K _ (ξ i))) =
      ∑ J ∈ (Finset.univ : Finset (Fin L)).powerset,
        AddMonoidAlgebra.single (∑ j ∈ J, g j)
          ((-1 : K) ^ (L - J.card) * ∏ i ∈ Finset.univ \ J, ξ i) := by
  classical
  suffices ∀ s : Finset (Fin L),
      (∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : K) - algebraMap K _ (ξ i))) =
        ∑ J ∈ s.powerset,
          AddMonoidAlgebra.single (∑ j ∈ J, g j)
            ((-1 : K) ^ (s.card - J.card) * ∏ i ∈ s \ J, ξ i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT himg
      rcases Finset.mem_image.mp himg with ⟨S, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a S))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset (Fin L))) :=
      fun S₁ hS₁ S₂ hS₂ heq ↦ by
      have ha₁ : a ∉ S₁ := fun hm ↦ ha (Finset.mem_powerset.mp hS₁ hm)
      have ha₂ : a ∉ S₂ := fun hm ↦ ha (Finset.mem_powerset.mp hS₂ hm)
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
        congrArg (Finset.erase · a) heq
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj, sub_mul, Finset.mul_sum, Finset.mul_sum, add_comm]
    have hmap1 :
        (∑ J ∈ s.powerset,
          AddMonoidAlgebra.single (g a + ∑ j ∈ J, g j)
            ((-1 : K) ^ ((insert a s).card - (insert a J).card) *
              ∏ i ∈ insert a s \ insert a J, ξ i)) =
        ∑ J ∈ s.powerset,
          AddMonoidAlgebra.single (g a) (1 : K) *
            AddMonoidAlgebra.single (∑ j ∈ J, g j)
              ((-1 : K) ^ (s.card - J.card) * ∏ i ∈ s \ J, ξ i) := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have haJ : a ∉ J := fun hm ↦ ha (Finset.mem_powerset.mp hJ hm)
      have hsdiff : insert a s \ insert a J = s \ J := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]; aesop
      rw [AddMonoidAlgebra.single_mul_single, one_mul, Finset.card_insert_of_notMem ha,
        Finset.card_insert_of_notMem haJ, Nat.succ_sub_succ_eq_sub, hsdiff]
    have hmap2 :
        (∑ J ∈ s.powerset,
          AddMonoidAlgebra.single (∑ j ∈ J, g j)
            ((-1 : K) ^ ((insert a s).card - J.card) * ∏ i ∈ insert a s \ J, ξ i)) =
        - ∑ J ∈ s.powerset,
          algebraMap K (AddMonoidAlgebra K G) (ξ a) *
            AddMonoidAlgebra.single (∑ j ∈ J, g j)
              ((-1 : K) ^ (s.card - J.card) * ∏ i ∈ s \ J, ξ i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have haJ : a ∉ J := fun hm ↦ ha (Finset.mem_powerset.mp hJ hm)
      have hJle : J.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
      have hsdiff : insert a s \ J = insert a (s \ J) :=
        Finset.insert_sdiff_of_notMem s haJ
      have ha_sdiff : a ∉ s \ J := fun hm ↦ ha (Finset.mem_sdiff.mp hm).1
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hJle, pow_succ', hsdiff,
        Finset.prod_insert ha_sdiff, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        AddMonoidAlgebra.single_mul_single, zero_add, ← AddMonoidAlgebra.single_neg]
      have hid : (algebraMap K K) (ξ a) = ξ a := rfl
      rw [hid]
      congr 1
      ring
    have hrhs_rew :
        (∑ J ∈ s.powerset,
          AddMonoidAlgebra.single (∑ j ∈ insert a J, g j)
            ((-1 : K) ^ ((insert a s).card - (insert a J).card) *
              ∏ i ∈ insert a s \ insert a J, ξ i)) +
          ∑ J ∈ s.powerset,
            AddMonoidAlgebra.single (∑ j ∈ J, g j)
              ((-1 : K) ^ ((insert a s).card - J.card) * ∏ i ∈ insert a s \ J, ξ i) =
        (∑ J ∈ s.powerset,
          AddMonoidAlgebra.single (g a + ∑ j ∈ J, g j)
            ((-1 : K) ^ ((insert a s).card - (insert a J).card) *
              ∏ i ∈ insert a s \ insert a J, ξ i)) +
          ∑ J ∈ s.powerset,
            AddMonoidAlgebra.single (∑ j ∈ J, g j)
              ((-1 : K) ^ ((insert a s).card - J.card) * ∏ i ∈ insert a s \ J, ξ i) := by
      congr 1
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have haJ : a ∉ J := fun hm ↦ ha (Finset.mem_powerset.mp hJ hm)
      rw [Finset.sum_insert haJ]
    have hM :
        (∑ J ∈ s.powerset,
            AddMonoidAlgebra.single (g a) (1 : K) *
              AddMonoidAlgebra.single (∑ j ∈ J, g j)
                ((-1 : K) ^ (s.card - J.card) * ∏ i ∈ s \ J, ξ i)) -
          ∑ J ∈ s.powerset,
            algebraMap K (AddMonoidAlgebra K G) (ξ a) *
              AddMonoidAlgebra.single (∑ j ∈ J, g j)
                ((-1 : K) ^ (s.card - J.card) * ∏ i ∈ s \ J, ξ i) =
        (∑ J ∈ s.powerset,
          AddMonoidAlgebra.single (g a + ∑ j ∈ J, g j)
            ((-1 : K) ^ ((insert a s).card - (insert a J).card) *
              ∏ i ∈ insert a s \ insert a J, ξ i)) +
          ∑ J ∈ s.powerset,
            AddMonoidAlgebra.single (∑ j ∈ J, g j)
              ((-1 : K) ^ ((insert a s).card - J.card) * ∏ i ∈ insert a s \ J, ξ i) := by
      rw [← hmap1, hmap2, sub_eq_add_neg]
    exact hM.trans hrhs_rew.symm

/-- **Group-algebra contradiction core**: if `g : Fin L → H × A` and `ξ : Fin L → Kˣ` satisfy
that for every character `χ : Multiplicative A →* Kˣ` there are at least `davenportConstant H`
indices `i` with `(ξ i : K) = χ (Multiplicative.ofAdd (g i).2)`, then `g` is not zero-sum-free. -/
theorem not_isZeroSumFree_of_exists_matchCount_ge {p : ℕ} [Fact p.Prime]
    {H A : Type*} [AddCommGroup H] [Finite H] [AddCommGroup A] [Finite A]
    (hH : IsAddPGroup p H) (hpA : ¬ p ∣ Nat.card A)
    {L : ℕ} (g : Fin L → H × A)
    (ξ : Fin L → (AlgebraicClosure (ZMod p))ˣ)
    (hξ : ∀ χ : Multiplicative A →* (AlgebraicClosure (ZMod p))ˣ,
      davenportConstant H ≤
        Nat.card {i : Fin L //
          (ξ i : AlgebraicClosure (ZMod p)) = χ (Multiplicative.ofAdd (g i).2)}) :
    ¬ AddCommMonoid.IsZeroSumFree g := by
  classical
  have hp : p.Prime := Fact.out
  intro hg
  let K := AlgebraicClosure (ZMod p)
  let F : AddMonoidAlgebra K (H × A) :=
    ∏ i : Fin L, (AddMonoidAlgebra.single (g i) (1 : K) - algebraMap K _ ((ξ i : Kˣ) : K))
  have hF0 : F = 0 := by
    apply characterProductAlgHom_injective p H A hpA
    rw [map_zero]
    ext1 χ
    change characterEvalAlgHom p H A χ F = 0
    simp only [F, map_prod, map_sub]
    have hcomm : ∀ x : K,
        (characterEvalAlgHom p H A χ) (algebraMap K (AddMonoidAlgebra K (H × A)) x) =
          algebraMap K (AddMonoidAlgebra K H) x := fun x ↦ AlgHom.commutes _ x
    simp_rw [hcomm]
    let Sχ : Finset (Fin L) :=
      Finset.univ.filter fun i : Fin L ↦ (ξ i : K) = χ (Multiplicative.ofAdd (g i).2)
    have hSχ_card : davenportConstant H ≤ Sχ.card := by
      have hsub : Nat.card {i : Fin L //
          (ξ i : K) = χ (Multiplicative.ofAdd (g i).2)} = Sχ.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact hsub ▸ hξ χ
    have hsplit :
        (∏ i : Fin L,
          (characterEvalAlgHom p H A χ (AddMonoidAlgebra.single (g i) (1 : K)) -
            algebraMap K (AddMonoidAlgebra K H) (ξ i : K))) =
        (∏ i ∈ Sχ,
          (characterEvalAlgHom p H A χ (AddMonoidAlgebra.single (g i) (1 : K)) -
            algebraMap K (AddMonoidAlgebra K H) (ξ i : K))) *
        (∏ i ∈ Finset.univ \ Sχ,
          (characterEvalAlgHom p H A χ (AddMonoidAlgebra.single (g i) (1 : K)) -
            algebraMap K (AddMonoidAlgebra K H) (ξ i : K))) := by
      have hdisj : Disjoint Sχ (Finset.univ \ Sχ) := disjoint_sdiff_self_right
      have hunion : Sχ ∪ (Finset.univ \ Sχ) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.prod_union hdisj, hunion]
    rw [hsplit]
    have hmem_I : ∀ i ∈ Sχ,
        (characterEvalAlgHom p H A χ (AddMonoidAlgebra.single (g i) (1 : K)) -
          algebraMap K (AddMonoidAlgebra K H) (ξ i : K)) ∈ augmentationIdeal K H := by
      intro i hi
      have heqi : (ξ i : K) = χ (Multiplicative.ofAdd (g i).2) := (Finset.mem_filter.mp hi).2
      rw [characterEvalAlgHom_single, one_mul, heqi, AddMonoidAlgebra.coe_algebraMap,
        Function.comp_apply]
      have hid : (algebraMap K K) ↑(χ (Multiplicative.ofAdd (g i).2)) =
          ↑(χ (Multiplicative.ofAdd (g i).2)) := rfl
      rw [hid]
      have hdiff_eq :
          ((χ (Multiplicative.ofAdd (g i).2) : Kˣ) : K) • AddMonoidAlgebra.single (g i).1 (1 : K) -
            AddMonoidAlgebra.single (0 : H) ((χ (Multiplicative.ofAdd (g i).2) : Kˣ) : K) =
          AddMonoidAlgebra.single (0 : H) ((χ (Multiplicative.ofAdd (g i).2) : Kˣ) : K) *
            (AddMonoidAlgebra.single (g i).1 (1 : K) - 1) := by
        rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, zero_add,
          AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hdiff_eq]
      exact Ideal.mul_mem_left _ _ (single_sub_one_mem_augmentationIdeal (g i).1)
    have hprod_pow :
        (∏ i ∈ Sχ,
          (characterEvalAlgHom p H A χ (AddMonoidAlgebra.single (g i) (1 : K)) -
            algebraMap K (AddMonoidAlgebra K H) (ξ i : K))) ∈
          (augmentationIdeal K H) ^ Sχ.card := by
      have hconst : (augmentationIdeal K H) ^ Sχ.card = ∏ _i ∈ Sχ, augmentationIdeal K H := by
        simp
      rw [hconst]
      exact Ideal.prod_mem_prod hmem_I
    have hle_bot : (augmentationIdeal K H) ^ Sχ.card ≤ ⊥ := by
      calc (augmentationIdeal K H) ^ Sχ.card
        _ ≤ (augmentationIdeal K H) ^ davenportConstant H := Ideal.pow_le_pow_right hSχ_card
        _ = ⊥ := augmentationIdeal_pow_davenportConstant_eq_bot hp hH K
    have hzero1 :
        (∏ i ∈ Sχ,
          (characterEvalAlgHom p H A χ (AddMonoidAlgebra.single (g i) (1 : K)) -
            algebraMap K (AddMonoidAlgebra K H) (ξ i : K))) = 0 :=
      (Submodule.mem_bot K).mp (hle_bot hprod_pow)
    rw [hzero1, zero_mul]
  have hcoeff0 : F.coeff 0 = (-1 : K) ^ L * ∏ i : Fin L, ((ξ i : Kˣ) : K) := by
    have hF_exp : F = ∑ J ∈ (Finset.univ : Finset (Fin L)).powerset,
        AddMonoidAlgebra.single (∑ j ∈ J, g j)
          ((-1 : K) ^ (L - J.card) * ∏ i ∈ Finset.univ \ J, ((ξ i : Kˣ) : K)) :=
      prod_single_sub_const_eq_sum_powerset L g (fun i ↦ ((ξ i : Kˣ) : K))
    rw [hF_exp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro J _ hJne
      have hne0 : ∑ j ∈ J, g j ≠ 0 :=
        AddCommMonoid.isZeroSumFree_iff.mp hg J (Finset.nonempty_iff_ne_empty.mpr hJne)
      simp [AddMonoidAlgebra.coeff_single, hne0]
    · intro hmem; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) hmem
  have hzero_coeff : F.coeff 0 = 0 := by rw [hF0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [hcoeff0] at hzero_coeff
  have hne : (-1 : K) ^ L * ∏ i : Fin L, ((ξ i : Kˣ) : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero L (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ξ i).ne_zero)
  exact hne hzero_coeff

end Probability

/-! ### 4. Sylow–Hall splitting and conditional bridge (`\label{thm:rank-exponent}`) -/

section SplittingAndBridge

private lemma exponent_quotient_le_pow_rank {A : Type*} [AddCommGroup A] [Finite A] :
    Nat.card A ≤ AddMonoid.exponent A ^ AddGroup.rank A := by
  classical
  obtain ⟨S, hScard, hScl⟩ := AddGroup.rank_spec A
  let Φ : (S → ZMod (AddMonoid.exponent A)) →+ A :=
    { toFun := fun c ↦ ∑ s : S, (c s).val • s.1
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply]
        have hterm : ∀ s : S, ((c₁ s + c₂ s).val : ℕ) • s.1 =
            (c₁ s).val • s.1 + (c₂ s).val • s.1 := fun s ↦ by
          have : NeZero (AddMonoid.exponent A) := inferInstance
          have hval : (c₁ s + c₂ s).val = ((c₁ s).val + (c₂ s).val) % AddMonoid.exponent A :=
            ZMod.val_add (c₁ s) (c₂ s)
          have hmod : (((c₁ s).val + (c₂ s).val) % AddMonoid.exponent A) • s.1 =
              ((c₁ s).val + (c₂ s).val) • s.1 := by
            have hq : ((c₁ s).val + (c₂ s).val) =
                AddMonoid.exponent A * (((c₁ s).val + (c₂ s).val) / AddMonoid.exponent A) +
                  ((c₁ s).val + (c₂ s).val) % AddMonoid.exponent A :=
              (Nat.div_add_mod _ _).symm
            calc (((c₁ s).val + (c₂ s).val) % AddMonoid.exponent A) • s.1
              _ = 0 + (((c₁ s).val + (c₂ s).val) % AddMonoid.exponent A) • s.1 :=
                  (zero_add _).symm
              _ = (AddMonoid.exponent A * (((c₁ s).val + (c₂ s).val) / AddMonoid.exponent A)) •
                    s.1 + (((c₁ s).val + (c₂ s).val) % AddMonoid.exponent A) • s.1 := by
                  rw [mul_comm (AddMonoid.exponent A), mul_nsmul',
                    AddMonoid.exponent_nsmul_eq_zero, nsmul_zero]
              _ = ((c₁ s).val + (c₂ s).val) • s.1 := by rw [← add_nsmul, ← hq]
          rw [hval, hmod, add_nsmul]
        simp_rw [hterm, Finset.sum_add_distrib] }
  have hS_sub : (S : Set A) ⊆ Φ.range := fun v hv ↦ by
    let s₀ : S := ⟨v, hv⟩
    have hexp1 : 1 ≤ AddMonoid.exponent A := NeZero.pos (AddMonoid.exponent A)
    rcases eq_or_lt_of_le hexp1 with hexp_eq1 | hexp_gt1
    · have : Subsingleton A := AddMonoid.exp_eq_one_iff.mp hexp_eq1.symm
      exact ⟨0, Subsingleton.elim _ _⟩
    · refine ⟨Pi.single (M := fun _ : S ↦ ZMod (AddMonoid.exponent A)) s₀ 1, ?_⟩
      change ∑ s : S,
        (Pi.single (M := fun _ : S ↦ ZMod (AddMonoid.exponent A)) s₀ (1 : ZMod _) s).val • s.1 = v
      rw [Finset.sum_eq_single s₀]
      · have : Fact (1 < AddMonoid.exponent A) := ⟨hexp_gt1⟩
        simp [s₀, ZMod.val_one]
      · intro s _ hs; simp [hs]
      · intro hs; exact absurd (Finset.mem_univ s₀) hs
  have htop : (⊤ : AddSubgroup A) ≤ Φ.range := hScl ▸ (AddSubgroup.closure_le Φ.range).mpr hS_sub
  have hcard := Nat.card_le_card_of_surjective Φ (AddMonoidHom.range_eq_top.mp (top_unique htop))
  have hScard_nat : Nat.card S = S.card := by simp
  have : NeZero (AddMonoid.exponent A) := inferInstance
  simpa [Nat.card_fun, Nat.card_zmod, hScard_nat, hScard] using hcard

private lemma davenportConstant_sub_one_le_of_isAddPGroup {p : ℕ} (hp : p.Prime)
    {H : Type*} [AddCommGroup H] [Finite H] (hH : IsAddPGroup p H) :
    davenportConstant H - 1 ≤ AddGroup.rank H * (AddMonoid.exponent H - 1) := by
  rw [hH.davenportConstant_eq_invariantFactorDavenportBound hp,
    invariantFactorDavenportBound_def, Nat.add_sub_cancel_left,
    rank_eq_length_invariantFactors]
  set d := invariantFactors H
  have hchain := isInvariantFactorChain_invariantFactors H
  have hle : ∀ x ∈ d, x ≤ AddMonoid.exponent H := fun x hx ↦ by
    rcases List.eq_nil_or_concat d with hnil | ⟨init, last, hinit⟩
    · simp [hnil] at hx
    · have hne : d ≠ [] := hinit ▸ by simp
      have hx_dvd : x ∣ d.getLast hne := hchain.dvd_getLast hne hx
      rw [getLast_invariantFactors_eq_exponent hne] at hx_dvd
      exact Nat.le_of_dvd (NeZero.pos (AddMonoid.exponent H)) hx_dvd
  have hle' : ∀ x ∈ d, x - 1 ≤ AddMonoid.exponent H - 1 := fun x hx ↦
    Nat.sub_le_sub_right (hle x hx) 1
  clear hle hchain
  suffices ∀ l : List ℕ, (∀ x ∈ l, x - 1 ≤ AddMonoid.exponent H - 1) →
      (l.map (fun d ↦ d - 1)).sum ≤ l.length * (AddMonoid.exponent H - 1) from
    this d hle'
  intro l hl
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha_le : a - 1 ≤ AddMonoid.exponent H - 1 := hl a List.mem_cons_self
    have hrest_le : (rest.map (fun d ↦ d - 1)).sum ≤ rest.length * (AddMonoid.exponent H - 1) :=
      ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    omega

/-- **Sylow–Hall splitting of a nontrivial finite abelian group**: for any nontrivial finite
additive abelian group $G$, there exists a prime $p \mid \exp(G)$ maximizing
$P = p^{v_p(\exp(G))}$ and a splitting $G \simeq_+ H \times A$ where $H$ is a $p$-group of exponent
$P$, $p \nmid |A|$, $A$ has exponent $Q$ with $P Q = \exp(G)$,
$\exp(G) \mid \mathrm{lcm}(1, \dots, P)$, $|A| \le Q^{r(G)}$, and
$D(H) - 1 \le r(G) (P - 1)$. -/
theorem exists_sylow_hall_splitting (G : Type*) [AddCommGroup G] [Finite G]
    [Nontrivial G] :
    ∃ (p P Q : ℕ) (H A : AddSubgroup G),
      p.Prime ∧ p ∣ AddMonoid.exponent G ∧
      P = p ^ (AddMonoid.exponent G).factorization p ∧
      Q = AddMonoid.exponent A ∧
      1 < P ∧ 0 < Q ∧ P * Q = AddMonoid.exponent G ∧
      AddMonoid.exponent G ∣ Nat.lcmUpto P ∧
      Nonempty (G ≃+ H × A) ∧
      IsAddPGroup p H ∧ ¬ p ∣ Nat.card A ∧
      AddMonoid.exponent H = P ∧
      Nat.card A ≤ Q ^ AddGroup.rank G ∧
      davenportConstant H - 1 ≤ AddGroup.rank G * (P - 1) := by
  classical
  have hexp_gt1 : 1 < AddMonoid.exponent G := AddMonoid.one_lt_exponent
  have hexp_ne0 : AddMonoid.exponent G ≠ 0 := (zero_lt_one.trans hexp_gt1).ne'
  let pf := (AddMonoid.exponent G).primeFactors
  have hpf_ne : pf.Nonempty := Nat.nonempty_primeFactors.mpr hexp_gt1
  obtain ⟨p, hp_mem, hp_max⟩ :=
    Finset.exists_max_image pf (fun ℓ ↦ ℓ ^ (AddMonoid.exponent G).factorization ℓ) hpf_ne
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ AddMonoid.exponent G := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_val_pos : 0 < (AddMonoid.exponent G).factorization p :=
    (hp.dvd_iff_one_le_factorization hexp_ne0).mp hp_dvd
  let P := p ^ (AddMonoid.exponent G).factorization p
  have hP_gt1 : 1 < P := Nat.one_lt_pow hp_val_pos.ne' hp.one_lt
  let H : AddSubgroup G := AddCommGroup.primaryComponent G p
  let q_ord := ordCompl[p] (Nat.card G)
  let A : AddSubgroup G := AddSubgroup.torsionBy G (q_ord : ℤ)
  have hcard_H : Nat.card H = p ^ (Nat.card G).factorization p :=
    TauCeti.AddCommGroup.natCard_primaryComponent G hp
  have hH_pgroup : IsAddPGroup p H := by
    have : Fact p.Prime := ⟨hp⟩
    exact IsAddPGroup.of_card hcard_H
  have hcop : Nat.Coprime (p ^ (Nat.card G).factorization p) q_ord :=
    (Nat.coprime_ordCompl hp Nat.card_pos.ne').pow_left _
  have hmul_card : p ^ (Nat.card G).factorization p * q_ord = Nat.card G :=
    Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) p
  have hHA_disj : Disjoint H A := by
    rw [disjoint_iff, AddSubgroup.eq_bot_iff_forall]
    intro x hx
    have hxH' : p ^ (Nat.card G).factorization p • x = 0 := by
      have hxH : x ∈ AddCommGroup.primaryComponent G p := hx.1
      rw [AddCommGroup.primaryComponent_eq_torsionBy_pow_factorization hp,
        AddSubgroup.torsionBy.nsmul_iff] at hxH
      exact hxH
    have hxA' : q_ord • x = 0 := by
      have hxA : x ∈ AddSubgroup.torsionBy G (q_ord : ℤ) := hx.2
      rw [AddSubgroup.torsionBy.nsmul_iff] at hxA
      exact hxA
    have hbez := Nat.gcd_eq_gcd_ab (p ^ (Nat.card G).factorization p) q_ord
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let u := Nat.gcdA (p ^ (Nat.card G).factorization p) q_ord
    let v := Nat.gcdB (p ^ (Nat.card G).factorization p) q_ord
    calc x = (1 : ℤ) • x := (one_zsmul x).symm
      _ = (((p ^ (Nat.card G).factorization p : ℕ) : ℤ) * u + ((q_ord : ℕ) : ℤ) * v) • x := by
          rw [← hbez]
      _ = (u * ((p ^ (Nat.card G).factorization p : ℕ) : ℤ)) • x +
            (v * ((q_ord : ℕ) : ℤ)) • x := by
          rw [← add_zsmul]; congr 1; ring
      _ = u • (p ^ (Nat.card G).factorization p • x) + v • (q_ord • x) := by
          rw [mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [hxH', hxA', zsmul_zero, zsmul_zero, add_zero]
  have hHA_sup : H ⊔ A = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hbez := Nat.gcd_eq_gcd_ab (p ^ (Nat.card G).factorization p) q_ord
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let u := Nat.gcdA (p ^ (Nat.card G).factorization p) q_ord
    let v := Nat.gcdB (p ^ (Nat.card G).factorization p) q_ord
    let xH : G := (v * (q_ord : ℤ)) • x
    let xA : G := (u * (p ^ (Nat.card G).factorization p : ℤ)) • x
    have hcast : ((p ^ (Nat.card G).factorization p : ℕ) : ℤ) * (q_ord : ℤ) = (Nat.card G : ℤ) := by
      exact_mod_cast hmul_card
    have hxH_mem : xH ∈ H := by
      change xH ∈ AddCommGroup.primaryComponent G p
      rw [AddCommGroup.primaryComponent_eq_torsionBy_pow_factorization hp,
        AddSubgroup.torsionBy.nsmul_iff, ← natCast_zsmul, ← mul_zsmul]
      calc (((p ^ (Nat.card G).factorization p : ℕ) : ℤ) * (v * (q_ord : ℤ))) • x
        _ = (v * (((p ^ (Nat.card G).factorization p : ℕ) : ℤ) * (q_ord : ℤ))) • x := by
            congr 1; ring
        _ = (v * (Nat.card G : ℤ)) • x := by rw [hcast]
        _ = v • (Nat.card G • x) := by rw [mul_zsmul, natCast_zsmul]
        _ = 0 := by rw [card_nsmul_eq_zero', zsmul_zero]
    have hxA_mem : xA ∈ A := by
      change xA ∈ AddSubgroup.torsionBy G (q_ord : ℤ)
      rw [AddSubgroup.torsionBy.nsmul_iff, ← natCast_zsmul, ← mul_zsmul]
      calc ((q_ord : ℤ) * (u * ((p ^ (Nat.card G).factorization p : ℕ) : ℤ))) • x
        _ = (u * (((p ^ (Nat.card G).factorization p : ℕ) : ℤ) * (q_ord : ℤ))) • x := by
            congr 1; ring
        _ = (u * (Nat.card G : ℤ)) • x := by rw [hcast]
        _ = u • (Nat.card G • x) := by rw [mul_zsmul, natCast_zsmul]
        _ = 0 := by rw [card_nsmul_eq_zero', zsmul_zero]
    have hsum : xH + xA = x := by
      calc xH + xA
        _ = (v * (q_ord : ℤ) + u * ((p ^ (Nat.card G).factorization p : ℕ) : ℤ)) • x :=
            (add_zsmul _ _ _).symm
        _ = (1 : ℤ) • x := by
            have hbez' :
                v * (q_ord : ℤ) + u * ((p ^ (Nat.card G).factorization p : ℕ) : ℤ) = 1 := by
              rw [hbez]; ring
            rw [hbez']
        _ = x := one_zsmul x
    rw [← hsum]
    exact AddSubgroup.add_mem_sup hxH_mem hxA_mem
  have hcomp : IsCompl H A := ⟨hHA_disj, codisjoint_iff.mpr hHA_sup⟩
  let f : H × A →+ G := H.subtype.coprod A.subtype
  have hf_bij : Function.Bijective f :=
    ⟨(injective_iff_map_eq_zero f).mpr fun ⟨⟨xh, hxh⟩, ⟨xa, hxa⟩⟩ h0 ↦ by
        change xh + xa = 0 at h0
        have hx0 : xh = 0 := AddSubgroup.mem_bot.mp
          (hcomp.inf_eq_bot ▸ ⟨hxh, (eq_neg_of_add_eq_zero_left h0) ▸ A.neg_mem hxa⟩)
        exact Prod.ext (Subtype.ext hx0) (Subtype.ext (by simpa [hx0] using h0)),
     fun x ↦
       let ⟨xh, hxh, xa, hxa, hsum⟩ := AddSubgroup.mem_sup.mp (hHA_sup ▸ AddSubgroup.mem_top x)
       ⟨(⟨xh, hxh⟩, ⟨xa, hxa⟩), hsum⟩⟩
  let e : G ≃+ H × A := (AddEquiv.ofBijective f hf_bij).symm
  have hcard_A : Nat.card A = q_ord := by
    have hc : Nat.card G = Nat.card H * Nat.card A := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod]
    rw [hcard_H] at hc
    have hc' : p ^ (Nat.card G).factorization p * Nat.card A =
        p ^ (Nat.card G).factorization p * q_ord := by
      rw [← hc, hmul_card]
    exact mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hc'
  have hp_not_dvd_A : ¬ p ∣ Nat.card A := by
    rw [hcard_A]
    exact hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp Nat.card_pos.ne')
  have hcop_HA : Nat.Coprime (AddMonoid.exponent H) (AddMonoid.exponent A) := by
    exact Nat.Coprime.coprime_dvd_left AddGroup.exponent_dvd_nat_card
      (Nat.Coprime.coprime_dvd_right AddGroup.exponent_dvd_nat_card
        (by rw [hcard_H, hcard_A]; exact hcop))
  have hexp_G : AddMonoid.exponent G = AddMonoid.exponent H * AddMonoid.exponent A := by
    rw [AddMonoid.exponent_eq_of_addEquiv e, AddMonoid.exponent_prod]
    exact hcop_HA.lcm_eq_mul
  have hexp_H_eq : AddMonoid.exponent H = P := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := hH_pgroup.exists_exponent_eq_pow
    have hk_le : k ≤ (AddMonoid.exponent G).factorization p := by
      have hdvd : p ^ k ∣ AddMonoid.exponent G := by
        rw [← hk, hexp_G]; exact dvd_mul_right _ _
      exact (hp.pow_dvd_iff_le_factorization hexp_ne0).mp hdvd
    have hge : (AddMonoid.exponent G).factorization p ≤ k := by
      have hp_not_A_exp : ¬ p ∣ AddMonoid.exponent A := fun hd ↦
        hp_not_dvd_A (hd.trans AddGroup.exponent_dvd_nat_card)
      have hcop_p_expA : Nat.Coprime P (AddMonoid.exponent A) :=
        (hp.coprime_iff_not_dvd.mpr hp_not_A_exp).pow_left _
      have hdvd : P ∣ AddMonoid.exponent H := by
        refine hcop_p_expA.dvd_of_dvd_mul_right ?_
        rw [← hexp_G]
        exact Nat.ordProj_dvd (AddMonoid.exponent G) p
      rw [hk] at hdvd
      have hdvd' := (hp.pow_dvd_iff_le_factorization (pow_ne_zero k hp.ne_zero)).mp hdvd
      rwa [hp.factorization_pow, Finsupp.single_eq_same] at hdvd'
    rw [hk, Nat.le_antisymm hk_le hge]
  have hQ_pos : 0 < AddMonoid.exponent A := NeZero.pos (AddMonoid.exponent A)
  have hexp_lcm : AddMonoid.exponent G ∣ Nat.lcmUpto P := by
    rw [Nat.dvd_lcmUpto_iff_ordProj_le]
    refine ⟨hexp_ne0, fun ℓ hℓ hℓ_dvd ↦ ?_⟩
    have hℓ_mem : ℓ ∈ pf := Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_dvd, hexp_ne0⟩
    exact hp_max ℓ hℓ_mem
  have hrankH : AddGroup.rank H ≤ AddGroup.rank G :=
    AddGroup.rank_le_of_surjective ((AddMonoidHom.fst H A).comp e.toAddMonoidHom)
      (Prod.fst_surjective.comp e.surjective)
  have hrankA : AddGroup.rank A ≤ AddGroup.rank G :=
    AddGroup.rank_le_of_surjective ((AddMonoidHom.snd H A).comp e.toAddMonoidHom)
      (Prod.snd_surjective.comp e.surjective)
  have hcard_A_le : Nat.card A ≤ AddMonoid.exponent A ^ AddGroup.rank G :=
    exponent_quotient_le_pow_rank.trans (Nat.pow_le_pow_right hQ_pos hrankA)
  have hdH_le : davenportConstant H - 1 ≤ AddGroup.rank G * (P - 1) := by
    calc davenportConstant H - 1
      _ ≤ AddGroup.rank H * (AddMonoid.exponent H - 1) :=
          davenportConstant_sub_one_le_of_isAddPGroup hp hH_pgroup
      _ = AddGroup.rank H * (P - 1) := by rw [hexp_H_eq]
      _ ≤ AddGroup.rank G * (P - 1) := Nat.mul_le_mul_right _ hrankH
  refine ⟨p, P, AddMonoid.exponent A, H, A,
    hp, hp_dvd, rfl, rfl, hP_gt1, hQ_pos, ?_, hexp_lcm,
    ⟨e⟩, hH_pgroup, hp_not_dvd_A, hexp_H_eq, hcard_A_le, hdH_le⟩
  rw [← hexp_H_eq, hexp_G]

/-- **Conditional rank–exponent Davenport bound**: for any $c > 1$, assuming the Chebyshev $\psi$
inequality $\psi(x) < (c - 1 - \log c) x + \log(c x) - (1 - 1 / c)$ for all $x \ge 2$, every
nontrivial finite additive abelian group $G$ satisfies $D(G) \le c\, r(G) \exp(G)$. -/
theorem davenportConstant_le_of_psi_bound (c : ℝ) (hc : 1 < c)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      Chebyshev.psi x < (c - 1 - Real.log c) * x + Real.log (c * x) - (1 - 1 / c))
    (G : Type*) [AddCommGroup G] [Finite G] [Nontrivial G] :
    (davenportConstant G : ℝ) ≤
      c * (AddGroup.rank G : ℝ) * (AddMonoid.exponent G : ℝ) := by
  classical
  obtain ⟨p, P, Q, H, A, hp, _, _, rfl, hP_gt1, hQ_pos, hPQ, hlcm, ⟨e⟩,
    hH_pgroup, hpA, _, hcard_A, hdH_le⟩ := exists_sylow_hall_splitting G
  let r := AddGroup.rank G
  have hr_pos : 0 < r := AddGroup.rank_pos G
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_pos
  rcases (by omega : AddMonoid.exponent A = 1 ∨ 2 ≤ AddMonoid.exponent A) with hQ1 | hQ2
  · have hdA1 : davenportConstant A = 1 :=
      davenportConstant_eq_one_iff.mpr (AddMonoid.exp_eq_one_iff.mp hQ1)
    have hprod_le : davenportConstant G ≤ davenportConstant H := by
      simpa [davenportConstant_congr e, hdA1] using davenportConstant_prod_le_mul H A
    have hdH1 : davenportConstant H ≤ r * (P - 1) + 1 := by
      have h1 : 1 ≤ davenportConstant H := one_le_davenportConstant H
      have h2 : davenportConstant H - 1 ≤ r * (P - 1) := hdH_le
      omega
    have hG_le : davenportConstant G ≤ r * P := by
      zify [hP_gt1.le] at hdH1 ⊢; nlinarith
    have hG_exp : P = AddMonoid.exponent G := by rw [← hPQ, hQ1, mul_one]
    have hG_leR : (davenportConstant G : ℝ) ≤ (r : ℝ) * (AddMonoid.exponent G : ℝ) := by
      exact_mod_cast hG_exp ▸ hG_le
    nlinarith [show 0 ≤ (r : ℝ) * (AddMonoid.exponent G : ℝ) by positivity]
  · by_contra! hgt
    let L : ℕ := Nat.floor (c * (r : ℝ) * (AddMonoid.exponent G : ℝ))
    have hc_pos : 0 < c := zero_lt_one.trans hc
    have hL_ge : c * (r : ℝ) * (AddMonoid.exponent G : ℝ) - 1 ≤ (L : ℝ) := by
      linarith [Nat.lt_floor_add_one (c * (r : ℝ) * (AddMonoid.exponent G : ℝ))]
    have hL_lt_D : L < davenportConstant G := by
      exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hgt
    obtain ⟨g, hg⟩ := exists_isZeroSumFree_of_lt_davenportConstant hL_lt_D
    let g' : Fin L → H × A := e ∘ g
    have hg' : AddCommMonoid.IsZeroSumFree g' := e.isZeroSumFree_comp_iff.mpr hg
    let u : ℝ := 1 - 1 / c
    let h : ℝ := c - 1 - Real.log c
    have hP_ge2 : (2 : ℝ) ≤ P := by exact_mod_cast hP_gt1
    have hQ_ge2 : (2 : ℝ) ≤ AddMonoid.exponent A := by exact_mod_cast hQ2
    have hP_pos : (0 : ℝ) < P := by linarith
    have hQ_posR : (0 : ℝ) < AddMonoid.exponent A := by linarith
    have hu_pos : 0 < u := sub_pos.mpr ((div_lt_one hc_pos).mpr hc)
    have hlog_Q :
        Real.log (AddMonoid.exponent A : ℝ) ≤ Chebyshev.psi (P : ℝ) - Real.log (P : ℝ) := by
      have hpsi_P : Chebyshev.psi (P : ℝ) = Real.log (Nat.lcmUpto P : ℝ) := by
        simpa using Chebyshev.psi_eq_log_lcmUpto P
      have hmul_le : (P : ℝ) * (AddMonoid.exponent A : ℝ) ≤ (Nat.lcmUpto P : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos P) (hPQ ▸ hlcm)
      have hlog_mul_le := Real.log_le_log (mul_pos hP_pos hQ_posR) hmul_le
      rw [Real.log_mul hP_pos.ne' hQ_posR.ne', ← hpsi_P] at hlog_mul_le
      linarith
    have hcard_A_pos : (0 : ℝ) < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hlog_card_A : Real.log (Nat.card A : ℝ) ≤
        (r : ℝ) * (Chebyshev.psi (P : ℝ) - Real.log (P : ℝ)) := by
      have h1 : (Nat.card A : ℝ) ≤ (AddMonoid.exponent A : ℝ) ^ r := by exact_mod_cast hcard_A
      have h2 : Real.log (Nat.card A : ℝ) ≤ (r : ℝ) * Real.log (AddMonoid.exponent A : ℝ) :=
        (Real.log_le_log hcard_A_pos h1).trans_eq (Real.log_pow _ r)
      exact h2.trans (mul_le_mul_of_nonneg_left hlog_Q (by positivity))
    let dH := davenportConstant H - 1
    have hdH_real : (dH : ℝ) ≤ (r : ℝ) * ((P : ℝ) - 1) := by
      have hcast : ((r * (P - 1) : ℕ) : ℝ) = (r : ℝ) * ((P : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hP_gt1.le, Nat.cast_one]
      exact (Nat.cast_le.mpr hdH_le).trans_eq hcast
    have hinner : Chebyshev.psi (P : ℝ) - h * (P : ℝ) - Real.log (c * (P : ℝ)) < -u := by
      linarith [hψ (P : ℝ) hP_ge2]
    have hPQ_real : (AddMonoid.exponent G : ℝ) = (P : ℝ) * (AddMonoid.exponent A : ℝ) := by
      exact_mod_cast hPQ.symm
    have hL_term : -(u * (L : ℝ) / (AddMonoid.exponent A : ℝ)) ≤
        -(r : ℝ) * (c - 1) * (P : ℝ) + u / (AddMonoid.exponent A : ℝ) := by
      have hL_ge' : c * (r : ℝ) * (P : ℝ) * (AddMonoid.exponent A : ℝ) - 1 ≤ (L : ℝ) := by
        rw [mul_assoc (c * (r : ℝ)), ← hPQ_real]; exact hL_ge
      have h1 : (c * (r : ℝ) * (P : ℝ) * (AddMonoid.exponent A : ℝ) - 1) /
          (AddMonoid.exponent A : ℝ) ≤ (L : ℝ) / (AddMonoid.exponent A : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hQ_posR.le
      have h2 : (c * (r : ℝ) * (P : ℝ) * (AddMonoid.exponent A : ℝ) - 1) /
          (AddMonoid.exponent A : ℝ) =
          c * (r : ℝ) * (P : ℝ) - 1 / (AddMonoid.exponent A : ℝ) := by field_simp
      have h3 := mul_le_mul_of_nonneg_left (h2 ▸ h1) hu_pos.le
      have h4 : u * (c * (r : ℝ) * (P : ℝ) - 1 / (AddMonoid.exponent A : ℝ)) =
          (r : ℝ) * (c - 1) * (P : ℝ) - u / (AddMonoid.exponent A : ℝ) := by
        dsimp [u]; field_simp
      linarith [show u * (L : ℝ) / (AddMonoid.exponent A : ℝ) =
        u * ((L : ℝ) / (AddMonoid.exponent A : ℝ)) by ring]
    have hexp_arg_lt :
        Real.log (Nat.card A : ℝ) +
          ((dH : ℝ) * Real.log c - u * (L : ℝ) / (AddMonoid.exponent A : ℝ)) < 0 := by
      have hdH_mul : (dH : ℝ) * Real.log c ≤ (r : ℝ) * ((P : ℝ) - 1) * Real.log c :=
        mul_le_mul_of_nonneg_right hdH_real (Real.log_nonneg hc.le)
      have hident :
          (r : ℝ) * (Chebyshev.psi (P : ℝ) - Real.log (P : ℝ)) +
            ((r : ℝ) * ((P : ℝ) - 1) * Real.log c -
              (r : ℝ) * (c - 1) * (P : ℝ) + u / (AddMonoid.exponent A : ℝ)) =
          (r : ℝ) * (Chebyshev.psi (P : ℝ) - h * (P : ℝ) - Real.log (c * (P : ℝ))) +
            u / (AddMonoid.exponent A : ℝ) := by
        rw [Real.log_mul hc_pos.ne' hP_pos.ne']
        dsimp [h]; ring
      have hmul : (r : ℝ) * (Chebyshev.psi (P : ℝ) - h * (P : ℝ) - Real.log (c * (P : ℝ))) <
          (r : ℝ) * (-u) := mul_lt_mul_of_pos_left hinner (by positivity)
      have hru : u ≤ (r : ℝ) * u := by nlinarith
      have huQ : u / (AddMonoid.exponent A : ℝ) ≤ u / 2 :=
        div_le_div_of_nonneg_left hu_pos.le (by norm_num) hQ_ge2
      linarith
    have hbound_lt : (Nat.card A : ℝ) *
        Real.exp ((dH : ℝ) * Real.log c - u * (L : ℝ) / (AddMonoid.exponent A : ℝ)) < 1 := by
      have heq : (Nat.card A : ℝ) *
          Real.exp ((dH : ℝ) * Real.log c - u * (L : ℝ) / (AddMonoid.exponent A : ℝ)) =
          Real.exp (Real.log (Nat.card A : ℝ) +
            ((dH : ℝ) * Real.log c - u * (L : ℝ) / (AddMonoid.exponent A : ℝ))) := by
        rw [Real.exp_add, Real.exp_log hcard_A_pos]
      exact heq ▸ Real.exp_lt_one_iff.mpr hexp_arg_lt
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ξ, hξ⟩ := exists_roots_all_matchCount_ge hpA (fun i ↦ (g' i).2) hc hbound_lt
    have hdH_succ : davenportConstant H = dH + 1 := by
      have := one_le_davenportConstant H; omega
    refine not_isZeroSumFree_of_exists_matchCount_ge hH_pgroup hpA g' (fun i ↦ (ξ i).1)
      (fun χ ↦ ?_) hg'
    rw [hdH_succ]
    exact hξ χ

/-- **Conditional rank–exponent Davenport bound (numerical specialization $c = 16 / 5$)**:
assuming the Chebyshev $\psi$ numerical inequality
$\psi(x) < (16/5 - 1 - \log(16/5))x + \log((16/5)x) - (1 - 5/16)$ for all $x \ge 2$, every
nontrivial finite additive abelian group $G$ satisfies $D(G) \le \frac{16}{5} r(G) \exp(G)$. -/
theorem davenportConstant_le_of_psi_numerical_bound
    (hψ : ∀ x : ℝ, 2 ≤ x →
      Chebyshev.psi x < ((16 / 5 : ℝ) - 1 - Real.log (16 / 5)) * x +
        Real.log ((16 / 5 : ℝ) * x) - (1 - 5 / 16))
    (G : Type*) [AddCommGroup G] [Finite G] [Nontrivial G] :
    (davenportConstant G : ℝ) ≤
      (16 / 5 : ℝ) * (AddGroup.rank G : ℝ) * (AddMonoid.exponent G : ℝ) := by
  refine davenportConstant_le_of_psi_bound (16 / 5) (by norm_num) (fun x hx ↦ ?_) G
  linarith [hψ x hx]

end SplittingAndBridge

end Papers.arxiv_2609_29878

end
