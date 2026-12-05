module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Plakosh, O. O. Pypka, "Dedekind
   Poisson Algebras over Arbitrary Fields", arXiv:2609.13767, https://arxiv.org/abs/2609.13767.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13767.CyclicCriterion

import Mathlib.Algebra.Algebra.Unitization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Associated Commutative Associative Algebra (Section 3)

Formalization of Section 3 of *Dedekind Poisson Algebras over
Arbitrary Fields* (`arXiv:2609.13767`) by A. I. Plakosh and O. O. Pypka.

## Main declarations

- `Papers.arxiv_2609_13767.prop_assoc_subalgebra_ideal`: in a Dedekind Poisson algebra `P`,
  every associative subalgebra of `P(+,\cdot)` is a Poisson subalgebra and an associative ideal.
- `Papers.arxiv_2609_13767.prop_outcalt_bridge`: outside characteristic `2`, `(P, *)` with
  `x * y = xy + [x, y]` is power-associative, and `P` is Dedekind Poisson iff `(P, *)` is an
  $H$-algebra.
- `Papers.arxiv_2609_13767.lemma_cyclic_finite`: every one-generated associative subalgebra of a
  Dedekind Poisson algebra is finite-dimensional.
- `Papers.arxiv_2609_13767.lemma_A2A_identity`: every finite-dimensional commutative associative
  algebra satisfying `A^2 = A` has an identity element.
- `Papers.arxiv_2609_13767.lemma_nonnil_idempotent`: any Dedekind Poisson algebra containing a
  non-nilpotent element contains a nonzero idempotent.
- `Papers.arxiv_2609_13767.lemma_unique_idempotent`: a Dedekind Poisson algebra contains at most
  one nonzero idempotent.
- `Papers.arxiv_2609_13767.nilIdealSubmodule`, `Papers.arxiv_2609_13767.nilSubalgebra`:
  canonical nil ideal consisting of all nilpotent elements of a commutative associative algebra `P`.
- `Papers.arxiv_2609_13767.prop_idempotent_nil`: idempotent--nil decomposition
  `P(+,\cdot) = E ⊕ N`, where `E = 0` or `E = F e` (`e^2 = e`, `e N = 0`) and
  `N = nilIdealSubmodule F P`.

## Source correspondence

From `dedekind_poisson_algebras.tex`:
- `\label{prop:assoc-subalgebra-ideal}`:
  `Papers.arxiv_2609_13767.prop_assoc_subalgebra_ideal`.
- `\label{prop:outcalt-bridge}`: `Papers.arxiv_2609_13767.prop_outcalt_bridge`.
- `\label{lem:cyclic-finite}`: `Papers.arxiv_2609_13767.lemma_cyclic_finite`.
- `\label{lem:A2A-identity}`: `Papers.arxiv_2609_13767.lemma_A2A_identity`.
- `\label{lem:nonnil-idempotent}`: `Papers.arxiv_2609_13767.lemma_nonnil_idempotent`.
- `\label{lem:unique-idempotent}`: `Papers.arxiv_2609_13767.lemma_unique_idempotent`.
- `\label{prop:idempotent-nil}`: `Papers.arxiv_2609_13767.prop_idempotent_nil`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13767

section SectionThree

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [SMulCommClass F P P]

/-- Every associative subalgebra `S : NonUnitalSubalgebra F P` of a Dedekind Poisson algebra
`(P, B)` is a Poisson subalgebra of `P` and a two-sided associative ideal of `P(+,\cdot)`. -/
theorem prop_assoc_subalgebra_ideal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    (S : NonUnitalSubalgebra F P) :
    B.IsNonUnitalPoissonSubalgebra S.toSubmodule ∧
      NonAssocAlgebra.IsTwoSidedIdealSubmodule F S.toSubmodule := by
  have hsub : B.IsNonUnitalPoissonSubalgebra S.toSubmodule := by
    refine ⟨fun _ hx _ hy ↦ S.mul_mem hx hy, fun x hx y hy ↦ ?_⟩
    have hcyc : B.IsNonUnitalPoissonIdeal (B.poissonAdjoin {x}) :=
      (lemma_cyclic_criterion B).mp hD x
    have hle : B.poissonAdjoin {x} ≤ S.toSubmodule := by
      rw [hB.poissonAdjoin_singleton_eq_adjoin x]
      exact NonUnitalAlgebra.adjoin_le (S := S) (Set.singleton_subset_iff.mpr hx)
    have hByx : B y x ∈ B.poissonAdjoin {x} :=
      hcyc.2 y x (LinearMap.mem_poissonAdjoin_singleton_self B x)
    rw [hB.skew x y]
    exact S.neg_mem (hle hByx)
  exact ⟨hsub, (hD S.toSubmodule hsub).isTwoSidedIdealSubmodule⟩

/-- Outcalt bridge outside characteristic `2`: when `ringChar F ≠ 2`, `(P, *)` with
`x * y = x y + B x y` is power-associative, its closed subspaces coincide with Poisson subalgebras,
its two-sided ideals coincide with Poisson ideals, and `P` is Dedekind iff `(P, *)` is an
$H$-algebra. -/
theorem prop_outcalt_bridge (hchar : ringChar F ≠ 2) {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) :
    IsPowerAssociative (LinearMap.BilinAlg (LinearMap.mul F P + B)) ∧
      (∀ H : Submodule F P, B.IsNonUnitalPoissonSubalgebra H ↔
        ∀ u ∈ H.map (LinearMap.toBilinAlg (LinearMap.mul F P + B)).toLinearMap,
          ∀ v ∈ H.map (LinearMap.toBilinAlg (LinearMap.mul F P + B)).toLinearMap,
            u * v ∈ H.map (LinearMap.toBilinAlg (LinearMap.mul F P + B)).toLinearMap) ∧
      (∀ I : Submodule F P, B.IsNonUnitalPoissonIdeal I ↔
        NonAssocAlgebra.IsTwoSidedIdealSubmodule F
          (I.map (LinearMap.toBilinAlg (LinearMap.mul F P + B)).toLinearMap)) ∧
      (B.IsDedekindPoisson ↔
        NonAssocAlgebra.IsHAlgebra F (LinearMap.BilinAlg (LinearMap.mul F P + B))) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  let inv2 : Invertible (2 : F) := invertibleOfNonzero h2
  exact ⟨hB.isPowerAssociative_bilinAlg_add,
    fun H ↦ LinearMap.isNonUnitalPoissonSubalgebra_iff_bilinAlg_add_closed hB H,
    fun I ↦ LinearMap.isNonUnitalPoissonIdeal_iff_bilinAlg_add_ideal hB I,
    LinearMap.isDedekindPoisson_iff_isHAlgebra_bilinAlg_add hB⟩

private theorem principalPow_mul_two (a : P) {k : ℕ} (hk : 1 ≤ k) :
    NonAssocAlgebra.principalPow (a * a) k = NonAssocAlgebra.principalPow a (2 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [NonAssocAlgebra.principalPow_succ (a * a) hm1, ih,
      show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega,
      NonAssocAlgebra.principalPow_add a (by omega) (by omega),
      NonAssocAlgebra.principalPow_succ a le_rfl, NonAssocAlgebra.principalPow_one]

/-- Every cyclic associative subalgebra `NonUnitalAlgebra.adjoin F {a}` of a Dedekind Poisson
algebra `(P, B)` is finite-dimensional over `F`. -/
theorem lemma_cyclic_finite {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) (a : P) :
    Module.Finite F (NonUnitalAlgebra.adjoin F ({a} : Set P)) := by
  classical
  let B2 : NonUnitalSubalgebra F P := NonUnitalAlgebra.adjoin F ({a * a} : Set P)
  have hB2_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule F B2.toSubmodule :=
    (prop_assoc_subalgebra_ideal hB hD B2).2
  have ha2 : a * a ∈ B2 := NonUnitalAlgebra.self_mem_adjoin_singleton F (a * a)
  have ha3 : NonAssocAlgebra.principalPow a 3 ∈ B2.toSubmodule := by
    change a * a * a ∈ B2
    rw [mul_comm (a * a) a]
    exact hB2_id.1 a (a * a) ha2
  have hB2_span : B2.toSubmodule =
      Submodule.span F {z : P | ∃ k ≥ 1, NonAssocAlgebra.principalPow (a * a) k = z} := by
    rw [← hB.poissonAdjoin_singleton_eq_adjoin (a * a)]
    exact hB.poissonAdjoin_singleton_eq_span_principalPow (a * a)
  rw [hB2_span, Submodule.mem_span_set] at ha3
  rcases ha3 with ⟨f, hsupp, hsum⟩
  let g : P → ℕ := fun z ↦ if h : ∃ k ≥ 1, NonAssocAlgebra.principalPow (a * a) k = z
    then Classical.choose h else 1
  have hg_spec : ∀ z ∈ f.support, 1 ≤ g z ∧ NonAssocAlgebra.principalPow a (2 * g z) = z := by
    intro z hz
    have hzs := hsupp hz
    simp only [Set.mem_ofPred_eq] at hzs
    have hg_eq : g z = Classical.choose hzs := by simp only [g, hzs, ↓reduceDIte]
    rw [hg_eq]
    have hspec := Classical.choose_spec hzs
    refine ⟨hspec.1, ?_⟩
    rw [← principalPow_mul_two a hspec.1, hspec.2]
  let t : Finset P := f.support.filter fun z ↦ f z ≠ 0 ∧ 2 ≤ g z
  let N : ℕ := if t.Nonempty then 2 * t.sup g else 3
  let S₀ : Submodule F P :=
    Submodule.span F
      (((Finset.Ico 1 N).image (NonAssocAlgebra.principalPow a) : Finset P) : Set P)
  have hS₀_lt : ∀ j : ℕ, 1 ≤ j → j < N → NonAssocAlgebra.principalPow a j ∈ S₀ := by
    intro j hj1 hjlt
    refine Submodule.subset_span ?_
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, hjlt⟩, rfl⟩
  have haN : NonAssocAlgebra.principalPow a N ∈ S₀ := by
    by_cases ht : t.Nonempty
    · have hN_eq : N = 2 * t.sup g := by simp only [N, ht, ↓reduceIte]
      rw [hN_eq]
      let M := t.sup g
      have hM_ge2 : 2 ≤ M := by
        obtain ⟨z₀, hz₀⟩ := ht
        exact le_trans (Finset.mem_filter.mp hz₀).2.2 (Finset.le_sup hz₀)
      obtain ⟨z₀, hz₀t, hz₀M'⟩ := t.exists_mem_eq_sup ht g
      have hz₀M : g z₀ = M := hz₀M'.symm
      have hz₀_supp : z₀ ∈ f.support := (Finset.mem_filter.mp hz₀t).1
      have hfz₀ : f z₀ ≠ 0 := (Finset.mem_filter.mp hz₀t).2.1
      have hsum' : NonAssocAlgebra.principalPow a 3 =
          f z₀ • z₀ + ∑ z ∈ f.support.erase z₀, f z • z := by
        rw [← hsum, Finsupp.sum, ← Finset.add_sum_erase f.support (fun z ↦ f z • z) hz₀_supp]
      have hrest : ∀ z ∈ f.support.erase z₀, f z • z ∈ S₀ := by
        intro z hz
        have hz_supp := (Finset.mem_erase.mp hz).2
        by_cases hf0 : f z = 0
        · rw [hf0, zero_smul]; exact zero_mem _
        · have hgz := hg_spec z hz_supp
          by_cases hz2 : 2 ≤ g z
          · have hzt : z ∈ t := Finset.mem_filter.mpr ⟨hz_supp, hf0, hz2⟩
            have hleM : g z ≤ M := Finset.le_sup hzt
            by_cases hlt : g z < M
            · rw [← hgz.2]
              exact S₀.smul_mem _ (hS₀_lt _ (by omega) (by rw [hN_eq]; omega))
            · have heqM : g z = M := by omega
              have heqz : z = z₀ := by
                rw [← hgz.2, heqM, ← hz₀M, (hg_spec z₀ hz₀_supp).2]
              exact False.elim ((Finset.mem_erase.mp hz).1 heqz)
          · have hgz1 : g z = 1 := by omega
            rw [← hgz.2, hgz1, mul_one]
            exact S₀.smul_mem _ (hS₀_lt 2 (by omega) (by rw [hN_eq]; omega))
      have hfz₀_eq : f z₀ • z₀ =
          NonAssocAlgebra.principalPow a 3 - ∑ z ∈ f.support.erase z₀, f z • z :=
        eq_sub_of_add_eq hsum'.symm
      have hz₀_mem : z₀ ∈ S₀ := by
        rw [show z₀ = (f z₀)⁻¹ • (f z₀ • z₀) by rw [smul_smul, inv_mul_cancel₀ hfz₀, one_smul],
          hfz₀_eq]
        refine S₀.smul_mem _ (S₀.sub_mem (hS₀_lt 3 (by omega) (by rw [hN_eq]; omega)) ?_)
        exact Submodule.sum_mem _ hrest
      rwa [← (hg_spec z₀ hz₀_supp).2, hz₀M] at hz₀_mem
    · have hN_eq : N = 3 := by simp only [N, ht, ↓reduceIte]
      rw [hN_eq, ← hsum, Finsupp.sum]
      refine Submodule.sum_mem _ fun z hz ↦ ?_
      by_cases hf0 : f z = 0
      · rw [hf0, zero_smul]; exact zero_mem _
      · have hgz := hg_spec z hz
        have hlt2 : g z < 2 := by
          by_contra hge
          exact ht ⟨z, Finset.mem_filter.mpr ⟨hz, hf0, by omega⟩⟩
        have hgz1 : g z = 1 := by omega
        rw [← hgz.2, hgz1, mul_one]
        exact S₀.smul_mem _ (hS₀_lt 2 (by omega) (by rw [hN_eq]; omega))
  have hN_pos : 1 ≤ N := by
    by_cases ht : t.Nonempty
    · have : 2 ≤ t.sup g := by
        obtain ⟨z₀, hz₀⟩ := ht
        exact le_trans (Finset.mem_filter.mp hz₀).2.2 (Finset.le_sup hz₀)
      simp only [N, ht, ↓reduceIte]; omega
    · simp only [N, ht, ↓reduceIte]; omega
  have hmem_span : ∀ n : ℕ, 1 ≤ n → NonAssocAlgebra.principalPow a n ∈ S₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      rcases lt_trichotomy n N with hlt | rfl | hgt
      · exact hS₀_lt n hn1 hlt
      · exact haN
      · have hd : 1 ≤ n - N := by omega
        have hdecomp : NonAssocAlgebra.principalPow a n =
            NonAssocAlgebra.principalPow a N * NonAssocAlgebra.principalPow a (n - N) := by
          rw [← NonAssocAlgebra.principalPow_add a hN_pos hd]
          exact congrArg (NonAssocAlgebra.principalPow a) (by omega)
        rw [hdecomp]
        have hx_mul : ∀ x ∈ S₀, x * NonAssocAlgebra.principalPow a (n - N) ∈ S₀ := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem w hw =>
            rw [Finset.mem_coe, Finset.mem_image] at hw
            rcases hw with ⟨j, hj, rfl⟩
            rw [Finset.mem_Ico] at hj
            rw [← NonAssocAlgebra.principalPow_add a hj.1 hd]
            exact ih (j + (n - N)) (by omega) (by omega)
          | zero => rw [zero_mul]; exact zero_mem _
          | add u v _ _ ihu ihv => rw [add_mul]; exact add_mem ihu ihv
          | smul r u _ ihu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ihu
        exact hx_mul _ haN
  have hadj_le : (NonUnitalAlgebra.adjoin F ({a} : Set P)).toSubmodule ≤ S₀ := by
    rw [← hB.poissonAdjoin_singleton_eq_adjoin a, hB.poissonAdjoin_singleton_eq_span_principalPow a,
      Submodule.span_le]
    rintro z ⟨n, hn, rfl⟩
    exact hmem_span n hn
  have hS₀_fin : Module.Finite F S₀ :=
    Module.Finite.span_of_finite F (Finset.finite_toSet _)
  exact Module.Finite.of_injective (Submodule.inclusion hadj_le)
    (Submodule.inclusion_injective hadj_le)

/-- Every finite-dimensional commutative associative algebra `A` over `F` satisfying `A^2 = A` has
a multiplicative identity element. -/
theorem lemma_A2A_identity {A : Type*} [NonUnitalCommRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [Module.Finite F A]
    (hsq : NonAssocAlgebra.squareSubmodule F A = ⊤) :
    ∃ e : A, ∀ x : A, e * x = x ∧ x * e = x :=
  NonAssocAlgebra.exists_mul_identity_of_squareSubmodule_eq_top hsq

/-- If `a : P` is non-nilpotent in a Dedekind Poisson algebra `(P, B)`, then the cyclic associative
subalgebra generated by `a` contains a nonzero idempotent. -/
theorem lemma_nonnil_idempotent_mem_adjoin {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {a : P} (ha : ¬ NonAssocAlgebra.IsNilpotentElem a) :
    ∃ e ∈ NonUnitalAlgebra.adjoin F ({a} : Set P), e ≠ 0 ∧ e * e = e := by
  classical
  let S : NonUnitalSubalgebra F P := NonUnitalAlgebra.adjoin F ({a} : Set P)
  have hSfin : Module.Finite F S := lemma_cyclic_finite hB hD a
  let f : ℕ → ℕ := fun n ↦ Module.finrank F (NonAssocAlgebra.lowerPower F S (n + 1))
  have hex : ∃ m : ℕ, ∃ k : ℕ, f k = m := ⟨f 0, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  have hle_succ : NonAssocAlgebra.lowerPower F S (k + 2) ≤
      NonAssocAlgebra.lowerPower F S (k + 1) :=
    NonAssocAlgebra.lowerPower_antitone F S (by omega) (by omega)
  have hfin_k : Module.Finite F (NonAssocAlgebra.lowerPower F S (k + 1)) := inferInstance
  have hfrank_le : f (k + 1) ≤ f k := Submodule.finrank_mono hle_succ
  have hfrank_ge : Nat.find hex ≤ f (k + 1) := Nat.find_min' hex ⟨k + 1, rfl⟩
  have hfrank_eq : f (k + 1) = f k := by omega
  have hstab : NonAssocAlgebra.lowerPower F S ((k + 1) + 1) =
      NonAssocAlgebra.lowerPower F S (k + 1) :=
    Submodule.eq_of_le_of_finrank_eq hle_succ hfrank_eq
  let m := k + 1
  have hm : 1 ≤ m := by omega
  have hC_eq : NonAssocAlgebra.lowerPower F S (m + m) = NonAssocAlgebra.lowerPower F S m :=
    NonAssocAlgebra.lowerPower_eq_of_lowerPower_succ_eq F S hm hstab (by omega)
  let C : Submodule F S := NonAssocAlgebra.lowerPower F S m
  let CAlg : NonUnitalSubalgebra F S :=
    C.toNonUnitalSubalgebra fun {x y} _ hy ↦
      (NonAssocAlgebra.isTwoSidedIdealSubmodule_lowerPower F S m).1 x y hy
  have hC_mul : NonAssocAlgebra.mulSubmodule F CAlg.toSubmodule CAlg.toSubmodule =
      CAlg.toSubmodule := by
    rw [Submodule.toNonUnitalSubalgebra_toSubmodule,
      NonAssocAlgebra.mulSubmodule_lowerPower F S hm hm, hC_eq]
  have hCsq : NonAssocAlgebra.squareSubmodule F CAlg = ⊤ :=
    NonAssocAlgebra.squareSubmodule_eq_top_of_mulSubmodule_self_eq F S CAlg hC_mul
  have hCfin : Module.Finite F CAlg :=
    Module.Finite.of_injective CAlg.toSubmodule.subtype Subtype.val_injective
  obtain ⟨eC, heC⟩ := lemma_A2A_identity (F := F) hCsq
  let aS : S := ⟨a, NonUnitalAlgebra.self_mem_adjoin_singleton F a⟩
  have haS_pow_mem : NonAssocAlgebra.principalPow aS m ∈ C :=
    NonAssocAlgebra.principalPow_mem_lowerPower F S aS hm
  have hpow_ne : ∀ n ≥ 1, ∀ (x : S),
      ((NonAssocAlgebra.principalPow x n : S) : P) = NonAssocAlgebra.principalPow (x : P) n := by
    intro n hn x
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction r with
    | zero => simp
    | succ r ih =>
      rw [NonAssocAlgebra.principalPow_succ x (by omega),
        NonAssocAlgebra.principalPow_succ (x : P) (by omega)]
      exact congrArg (· * (x : P)) ih
  have haS_pow_ne0 : (⟨NonAssocAlgebra.principalPow aS m, haS_pow_mem⟩ : CAlg) ≠ 0 := by
    intro hzero
    apply ha
    refine ⟨m, hm, ?_⟩
    rw [← hpow_ne m hm aS]
    exact congrArg (fun u : CAlg ↦ ((u : S) : P)) hzero
  have heC_ne0 : eC ≠ 0 := by
    intro h0
    have hmul := (heC ⟨NonAssocAlgebra.principalPow aS m, haS_pow_mem⟩).1
    rw [h0, zero_mul] at hmul
    exact haS_pow_ne0 hmul.symm
  refine ⟨((eC : S) : P), eC.1.2, ?_, ?_⟩
  · intro h0
    apply heC_ne0
    exact Subtype.ext (Subtype.ext h0)
  · exact congrArg (fun u : CAlg ↦ ((u : S) : P)) (heC eC).1

/-- If a Dedekind Poisson algebra `(P, B)` contains a non-nilpotent element in `P(+,\cdot)`,
then it contains a nonzero idempotent. -/
theorem lemma_nonnil_idempotent {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    (hnonnil : ∃ a : P, ¬ NonAssocAlgebra.IsNilpotentElem a) :
    ∃ e : P, e ≠ 0 ∧ e * e = e := by
  rcases hnonnil with ⟨a, ha⟩
  rcases lemma_nonnil_idempotent_mem_adjoin hB hD ha with ⟨e, _, he0, hee⟩
  exact ⟨e, he0, hee⟩

private def idempotentSubalgebra (e : P) (he : e * e = e) :
    NonUnitalSubalgebra F P where
  toSubmodule := Submodule.span F ({e} : Set P)
  mul_mem' {x y} hx hy := by
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩
    rw [smul_mul_assoc, mul_smul_comm, he, smul_smul, mul_comm a b]

/-- A Dedekind Poisson algebra `(P, B)` contains at most one nonzero idempotent in `P(+,\cdot)`. -/
theorem lemma_unique_idempotent {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {e f : P} (he0 : e ≠ 0) (he : e * e = e) (hf0 : f ≠ 0) (hf : f * f = f) :
    e = f := by
  by_contra hne
  have hf_not_mem : f ∉ Submodule.span F ({e} : Set P) := by
    intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    have hcf : c • e = (c * c) • e := by
      calc
        c • e = (c • e) * (c • e) := hf.symm
        _ = (c * c) • (e * e) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
        _ = (c * c) • e := by rw [he]
    have hc0 : c ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hf0
      exact hf0 rfl
    have hc1 : (c * (c - 1)) • e = 0 := by
      rw [mul_sub, mul_one, sub_smul, ← hcf, sub_self]
    have hc1' : c * (c - 1) = 0 := by
      rcases smul_eq_zero.mp hc1 with h | h
      · exact h
      · exact False.elim (he0 h)
    have hce : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hc1').resolve_left hc0)
    exact hne (by rw [hce, one_smul])
  have hspan_e_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule F (Submodule.span F ({e} : Set P)) :=
    (prop_assoc_subalgebra_ideal hB hD (idempotentSubalgebra e he)).2
  have hspan_f_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule F (Submodule.span F ({f} : Set P)) :=
    (prop_assoc_subalgebra_ideal hB hD (idempotentSubalgebra f hf)).2
  have hef_e : e * f ∈ Submodule.span F ({e} : Set P) :=
    hspan_e_id.2 e (Submodule.subset_span (Set.mem_singleton e)) f
  have hef_f : e * f ∈ Submodule.span F ({f} : Set P) :=
    hspan_f_id.1 e f (Submodule.subset_span (Set.mem_singleton f))
  rcases Submodule.mem_span_singleton.mp hef_f with ⟨a, ha⟩
  rcases Submodule.mem_span_singleton.mp hef_e with ⟨b, hb⟩
  have ha0 : a = 0 := by
    by_contra hane
    apply hf_not_mem
    refine Submodule.mem_span_singleton.mpr ⟨a⁻¹ * b, ?_⟩
    rw [mul_smul, hb, ← ha, inv_smul_smul₀ hane]
  have hef0 : e * f = 0 := by rw [← ha, ha0, zero_smul]
  have hfe0 : f * e = 0 := mul_comm f e ▸ hef0
  have hef_idem : (e + f) * (e + f) = e + f := by
    rw [add_mul, mul_add, mul_add, he, hf, hef0, hfe0, add_zero, zero_add]
  have hspan_ef_id :
      NonAssocAlgebra.IsTwoSidedIdealSubmodule F (Submodule.span F ({e + f} : Set P)) :=
    (prop_assoc_subalgebra_ideal hB hD (idempotentSubalgebra (e + f) hef_idem)).2
  have he_mem_mul : e * (e + f) ∈ Submodule.span F ({e + f} : Set P) :=
    hspan_ef_id.1 e (e + f) (Submodule.subset_span (Set.mem_singleton (e + f)))
  have hmul : e * (e + f) = e := by rw [mul_add, he, hef0, add_zero]
  have he_mem : e ∈ Submodule.span F ({e + f} : Set P) := by
    rwa [hmul] at he_mem_mul
  rcases Submodule.mem_span_singleton.mp he_mem with ⟨c, hc⟩
  have hmul_f : f * e = f * (c • (e + f)) := congrArg (f * ·) hc.symm
  rw [hfe0, mul_smul_comm, mul_add, hfe0, hf, zero_add] at hmul_f
  have hc0 : c = 0 := (smul_eq_zero.mp hmul_f.symm).resolve_right hf0
  rw [hc0, zero_smul] at hc
  exact he0 hc.symm

end SectionThree

section NilSubmodule

private theorem principalPow_inr {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P] (x : P) {k : ℕ} (hk : 1 ≤ k) :
    (Unitization.inr (NonAssocAlgebra.principalPow x k) : Unitization F P) =
      (Unitization.inr x : Unitization F P) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [NonAssocAlgebra.principalPow_succ x (by omega), Unitization.inr_mul, ih, ← pow_succ]

private theorem isNilpotentElem_iff_isNilpotent_inr {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [SMulCommClass F P P] (x : P) :
    NonAssocAlgebra.IsNilpotentElem x ↔
      _root_.IsNilpotent (Unitization.inr x : Unitization F P) := by
  constructor
  · rintro ⟨k, hk, h0⟩
    refine ⟨k, ?_⟩
    rw [← principalPow_inr (F := F) x hk, h0, Unitization.inr_zero F]
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · rw [pow_zero] at hk
      have hfst : (1 : Unitization F P).fst = (0 : Unitization F P).fst :=
        congrArg (fun u : Unitization F P ↦ u.fst) hk
      simp at hfst
    · refine ⟨k + 1, by omega, Unitization.inr_injective (R := F) ?_⟩
      rw [principalPow_inr (F := F) x (by omega), hk, Unitization.inr_zero F]

/-- The associative nilradical `{x : P | NonAssocAlgebra.IsNilpotentElem x}` of a commutative
associative algebra `P` over `F`. -/
def nilIdealSubmodule (F P : Type*) [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P] : Submodule F P where
  carrier := {x : P | NonAssocAlgebra.IsNilpotentElem x}
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, isNilpotentElem_iff_isNilpotent_inr (F := F)] at ha hb ⊢
    rw [Unitization.inr_add]
    exact (Commute.all _ _).isNilpotent_add ha hb
  zero_mem' := NonAssocAlgebra.isNilpotentElem_zero
  smul_mem' r {x} hx := by
    rw [Set.mem_ofPred_eq, isNilpotentElem_iff_isNilpotent_inr (F := F)] at hx ⊢
    change _root_.IsNilpotent (Unitization.inrNonUnitalAlgHom F P (r • x))
    rw [map_smul, Algebra.smul_def]
    exact (Commute.all _ _).isNilpotent_mul_left hx

/-- Definitional carrier equality for `Papers.arxiv_2609_13767.nilIdealSubmodule`. -/
theorem nilIdealSubmodule_def (F P : Type*) [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P] :
    (nilIdealSubmodule F P : Set P) = {x : P | NonAssocAlgebra.IsNilpotentElem x} := rfl

/-- Membership in `Papers.arxiv_2609_13767.nilIdealSubmodule F P` coincides with associative
nilpotency. -/
@[simp, grind =]
theorem mem_nilIdealSubmodule_iff {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P] {x : P} :
    x ∈ nilIdealSubmodule F P ↔ NonAssocAlgebra.IsNilpotentElem x := Iff.rfl

/-- `nilIdealSubmodule F P` is a two-sided associative ideal of `P(+,\cdot)`. -/
theorem isTwoSidedIdealSubmodule_nilIdealSubmodule (F P : Type*) [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [SMulCommClass F P P] :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule F (nilIdealSubmodule F P) := by
  refine ⟨fun x y hy ↦ ?_, fun y hy x ↦ ?_⟩
  · rw [mem_nilIdealSubmodule_iff, isNilpotentElem_iff_isNilpotent_inr (F := F),
      Unitization.inr_mul]
    exact (Commute.all _ _).isNilpotent_mul_left
      ((isNilpotentElem_iff_isNilpotent_inr (F := F) y).mp hy)
  · rw [mul_comm, mem_nilIdealSubmodule_iff, isNilpotentElem_iff_isNilpotent_inr (F := F),
      Unitization.inr_mul]
    exact (Commute.all _ _).isNilpotent_mul_left
      ((isNilpotentElem_iff_isNilpotent_inr (F := F) y).mp hy)

/-- The associative nilradical of `P(+,\cdot)` bundled as a `NonUnitalSubalgebra F P`. -/
def nilSubalgebra (F P : Type*) [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P] : NonUnitalSubalgebra F P :=
  (nilIdealSubmodule F P).toNonUnitalSubalgebra fun x y _ hy ↦
    (isTwoSidedIdealSubmodule_nilIdealSubmodule F P).1 x y hy

/-- `toSubmodule` of `nilSubalgebra F P` is `nilIdealSubmodule F P`. -/
@[simp, grind =]
theorem toSubmodule_nilSubalgebra (F P : Type*) [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P] :
    (nilSubalgebra F P).toSubmodule = nilIdealSubmodule F P :=
  SetLike.coe_injective rfl

/-- Membership in `nilSubalgebra F P` coincides with associative nilpotency. -/
@[simp, grind =]
theorem mem_nilSubalgebra_iff {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P] {x : P} :
    x ∈ nilSubalgebra F P ↔ NonAssocAlgebra.IsNilpotentElem x :=
  Submodule.mem_toNonUnitalSubalgebra

end NilSubmodule

section IdempotentNilDecomp

private theorem idempotent_mul_principalPow {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] (e x : P) {c : F}
    (hcx : e * x = c • e) {k : ℕ} (hk : 1 ≤ k) :
    e * NonAssocAlgebra.principalPow x k = (c ^ k) • e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simpa using hcx
  | succ m ih =>
    rw [NonAssocAlgebra.principalPow_succ x (by omega), ← mul_assoc, ih,
      smul_mul_assoc, hcx, smul_smul, ← pow_succ]

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [SMulCommClass F P P]

/-- In a Dedekind Poisson algebra `(P, B)`, any idempotent `e` annihilates every nilpotent element
`n ∈ nilIdealSubmodule F P`. -/
theorem lemma_mul_eq_zero_of_isIdempotent_mem_nil {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {e n : P} (he : e * e = e) (hn : n ∈ nilIdealSubmodule F P) : e * n = 0 := by
  by_cases he0 : e = 0
  · rw [he0, zero_mul]
  · have hspan_id :
        NonAssocAlgebra.IsTwoSidedIdealSubmodule F (Submodule.span F ({e} : Set P)) :=
      (prop_assoc_subalgebra_ideal hB hD (idempotentSubalgebra e he)).2
    have hmem : e * n ∈ Submodule.span F ({e} : Set P) :=
      hspan_id.2 e (Submodule.subset_span (Set.mem_singleton e)) n
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    rcases hn with ⟨k, hk, hnk⟩
    have hpow := idempotent_mul_principalPow e n hc.symm hk
    rw [hnk, mul_zero] at hpow
    have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hpow.symm).resolve_right he0)
    rw [← hc, hc0, zero_smul]

/-- For a nonzero idempotent `e` in a Dedekind Poisson algebra `(P, B)`, the kernel of left
multiplication `x ↦ e * x` coincides with `nilIdealSubmodule F P`. -/
theorem ker_mul_eq_nilIdealSubmodule_of_isIdempotent {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {e : P} (he0 : e ≠ 0) (he : e * e = e) :
    LinearMap.ker (LinearMap.mul F P e) = nilIdealSubmodule F P := by
  ext n
  rw [LinearMap.mem_ker, LinearMap.mul_apply']
  constructor
  · intro hen
    by_contra hnot
    obtain ⟨f, hfS, hf0, hff⟩ := lemma_nonnil_idempotent_mem_adjoin hB hD hnot
    have hker_sub : NonUnitalAlgebra.adjoin F ({n} : Set P) ≤
        { toSubmodule := LinearMap.ker (LinearMap.mul F P e)
          mul_mem' := fun {x y} hx _ ↦ by
            change e * (x * y) = 0
            rw [← mul_assoc]
            change e * x = 0 at hx
            rw [hx, zero_mul] } := by
      refine NonUnitalAlgebra.adjoin_le fun z hz ↦ ?_
      rw [Set.mem_singleton_iff.mp hz]
      exact hen
    have hef : e * f = 0 := hker_sub hfS
    have heqf := lemma_unique_idempotent hB hD he0 he hf0 hff
    rw [heqf, hff] at hef
    exact hf0 hef
  · exact lemma_mul_eq_zero_of_isIdempotent_mem_nil hB hD he

/-- For a nonzero idempotent `e` in a Dedekind Poisson algebra `(P, B)`,
`P(+,\cdot) = F e ⊕ nilIdealSubmodule F P`. -/
theorem isCompl_span_idempotent_nilIdealSubmodule {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {e : P} (he0 : e ≠ 0) (he : e * e = e) :
    IsCompl (Submodule.span F ({e} : Set P)) (nilIdealSubmodule F P) := by
  have hker := ker_mul_eq_nilIdealSubmodule_of_isIdempotent hB hD he0 he
  rw [← hker, isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxe, hxker⟩
    rcases Submodule.mem_span_singleton.mp hxe with ⟨c, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.mul_apply', mul_smul_comm, he] at hxker
    have hc0 : c = 0 := (smul_eq_zero.mp hxker).resolve_right he0
    simp [hc0]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hspan_id :
        NonAssocAlgebra.IsTwoSidedIdealSubmodule F (Submodule.span F ({e} : Set P)) :=
      (prop_assoc_subalgebra_ideal hB hD (idempotentSubalgebra e he)).2
    have hex_mem : e * x ∈ Submodule.span F ({e} : Set P) :=
      hspan_id.2 e (Submodule.subset_span (Set.mem_singleton e)) x
    have hrem : x - e * x ∈ LinearMap.ker (LinearMap.mul F P e) := by
      rw [LinearMap.mem_ker, LinearMap.mul_apply', mul_sub, ← mul_assoc, he, sub_self]
    rw [show x = e * x + (x - e * x) by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hex_mem) (Submodule.mem_sup_right hrem)

/-- **Idempotent--nil decomposition**: for any Dedekind Poisson algebra `(P, B)` over an arbitrary
field `F`, `P(+,\cdot) = E ⊕ N` where `N = nilIdealSubmodule F P` consists of all nilpotent
elements and either `E = ⊥` or `E = F e` for a nonzero idempotent `e` satisfying `e * n = 0` for
all `n ∈ N`. -/
theorem prop_idempotent_nil {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    ∃ E : Submodule F P, IsCompl E (nilIdealSubmodule F P) ∧
      (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
        ∀ n ∈ nilIdealSubmodule F P, e * n = 0) := by
  by_cases hid : ∃ e : P, e ≠ 0 ∧ e * e = e
  · rcases hid with ⟨e, he0, he⟩
    refine ⟨Submodule.span F {e}, isCompl_span_idempotent_nilIdealSubmodule hB hD he0 he,
      Or.inr ⟨e, he0, he, rfl, fun n hn ↦
        lemma_mul_eq_zero_of_isIdempotent_mem_nil hB hD he hn⟩⟩
  · have hnil : nilIdealSubmodule F P = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [mem_nilIdealSubmodule_iff]
      by_contra hnot
      exact hid (lemma_nonnil_idempotent hB hD ⟨x, hnot⟩)
    rw [hnil]
    exact ⟨⊥, isCompl_bot_top, Or.inl rfl⟩

end IdempotentNilDecomp

end Papers.arxiv_2609_13767

end
