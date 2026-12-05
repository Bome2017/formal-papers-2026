module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10821.SignedMeasures

import Mathlib.RingTheory.Ideal.Operations

/-!
# Coset-Constant Signed Measures and Coset-Averaging Projections

This module formalizes quotient reductions modulo submodules and ideals, translations on
additive modules, the coset-constant subspaces $\mathcal{P}(M, N)$, pullback and pushforward
equivalences with $(M / N) \to \mathbb{R}$, and the self-adjoint idempotent coset-averaging
projections $\mathrm{proj}_N$.

## Main declarations

- `signedModSubmodule`, `signedModIdeal`, `signedTranslate`: quotient reductions modulo
  submodules and ideals, and translations on additive modules.
- `cosetConstSubspace`, `cosetConstPullbackEquiv`, `cosetConstPushforwardEquiv`,
  `cosetAvgProj`: coset-constant signed measures $\mathcal{P}(M, N)$, equivalences with
  $(M / N) \to \mathbb{R}$, and self-adjoint coset-averaging projections $\mathrm{proj}_N$.

## Source correspondence

Source file: `decompositionone.tex`:

- Coset-constant measures $\mathcal{P}(M, N)$ and $\mathrm{proj}_N$: `cosetConstSubspace`,
  `cosetConstPullbackEquiv`, `cosetConstPushforwardEquiv`, `cosetAvgProj`,
  `cosetAvgProj_cosetAvgProj`.
- `\label{sublem:orthogonal}`: `mem_ker_cosetAvgProj_iff`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_10821

section ModuleQuotientAndTranslation

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Quotient reduction $\nu \bmod N : (M / N) \to \mathbb{R}$ modulo a submodule $N$. -/
noncomputable def signedModSubmodule (N : Submodule R M) (ν : M → ℝ) : (M ⧸ N) → ℝ :=
  signedPushforward N.mkQ ν

lemma signedModSubmodule_def (N : Submodule R M) (ν : M → ℝ) :
    signedModSubmodule N ν = signedPushforward N.mkQ ν := rfl
@[simp, grind =] lemma signedModSubmodule_apply (N : Submodule R M) (ν : M → ℝ) (q : M ⧸ N) :
    signedModSubmodule N ν q = ∑' x : {x : M // N.mkQ x = q}, ν x.1 := rfl

/-- Quotient reduction $\nu \bmod I : (M / I M) \to \mathbb{R}$ modulo an ideal $I$. -/
noncomputable def signedModIdeal (I : Ideal R) (ν : M → ℝ) :
    (M ⧸ (I • (⊤ : Submodule R M))) → ℝ :=
  signedModSubmodule (I • ⊤) ν

lemma signedModIdeal_def (I : Ideal R) (ν : M → ℝ) :
    signedModIdeal I ν = signedModSubmodule (I • ⊤) ν := rfl

theorem signedPushforward_factor_signedModSubmodule [Finite M] {N₁ N₂ : Submodule R M}
    (h : N₁ ≤ N₂) (ν : M → ℝ) :
    signedPushforward (Submodule.factor h) (signedModSubmodule N₁ ν) = signedModSubmodule N₂ ν := by
  rw [signedModSubmodule_def, signedModSubmodule_def, ← signedPushforward_comp]; rfl

theorem signedPushforward_factor_signedModIdeal [Finite M] {I J : Ideal R} (h : I ≤ J)
    (ν : M → ℝ) :
    signedPushforward (Submodule.factor (Submodule.smul_mono_left h)) (signedModIdeal I ν) =
      signedModIdeal J ν :=
  signedPushforward_factor_signedModSubmodule (Submodule.smul_mono_left h) ν

theorem signedModIdeal_top_eq_zero_of_signedTotalMass_eq_zero [Finite M] {ν : M → ℝ}
    (hν : signedTotalMass ν = 0) :
    signedModIdeal (⊤ : Ideal R) ν = 0 := by
  have hsub : Subsingleton (M ⧸ ((⊤ : Ideal R) • (⊤ : Submodule R M))) :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.top_smul _)
  have htot : signedTotalMass (signedModIdeal (⊤ : Ideal R) ν) = 0 := by
    rw [signedModIdeal_def, signedModSubmodule_def, signedTotalMass_signedPushforward, hν]
  ext q
  cases nonempty_fintype (M ⧸ ((⊤ : Ideal R) • (⊤ : Submodule R M)))
  rw [signedTotalMass_def, tsum_fintype] at htot
  rw [Finset.sum_eq_single q (fun q' _ hne ↦ absurd (Subsingleton.elim q' q) hne)
    (by simp)] at htot
  exact htot

/-- Translation `(signedTranslate m ν) x = ν (x + m)` of a signed measure. -/
def signedTranslate {M : Type*} [Add M] (m : M) (ν : M → ℝ) (x : M) : ℝ := ν (x + m)

lemma signedTranslate_def {M : Type*} [Add M] (m : M) (ν : M → ℝ) :
    signedTranslate m ν = fun x ↦ ν (x + m) := rfl
@[simp, grind =] lemma signedTranslate_apply {M : Type*} [Add M] (m : M) (ν : M → ℝ) (x : M) :
    signedTranslate m ν x = ν (x + m) := rfl
@[simp, grind =] lemma signedTranslate_zero {M : Type*} [AddMonoid M] (ν : M → ℝ) :
    signedTranslate (0 : M) ν = ν := by ext x; simp
@[simp, grind =] lemma signedTranslate_neg_self {M : Type*} [AddGroup M] (m : M) (ν : M → ℝ) :
    signedTranslate (-m) (signedTranslate m ν) = ν := by ext x; simp [add_assoc]

end ModuleQuotientAndTranslation

section CosetConstAndAvgProj

section SemiringCoset

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

lemma neg_mem_submodule_of_finite [Finite M] (N : Submodule R M) {n : M} (hn : n ∈ N) :
    -n ∈ N := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ k • n)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hlt
  have hj : i • n + (j - i) • n = i • n := by
    rw [← add_nsmul, Nat.add_sub_cancel' hlt.le, ← heq]
  have hzero : (j - i) • n = 0 := add_left_cancel (a := i • n) (by simpa using hj)
  have hneg : -n = (j - i - 1) • n := by
    rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add]
    have hsplit : (j - i - 1) • n + n = (j - i) • n := by
      rw [← succ_nsmul, Nat.sub_add_cancel hpos]
    rw [hsplit, hzero]
  rw [hneg]; exact N.nsmul_mem hn (j - i - 1)

variable (R) in
/-- The $\mathbb{R}$-subspace $\mathcal{P}(M, N)$ of $N$-coset-constant signed measures. -/
def cosetConstSubspace (N : Submodule R M) : Submodule ℝ (M → ℝ) where
  carrier := {ν : M → ℝ | ∀ (x : M) (n : N), ν (x + n.1) = ν x}
  add_mem' hμ hν x n := by simp [hμ x n, hν x n]
  zero_mem' _ _ := rfl
  smul_mem' c _ hν x n := by simp [hν x n]

lemma cosetConstSubspace_def (N : Submodule R M) :
    (cosetConstSubspace R N : Set (M → ℝ)) =
      {ν : M → ℝ | ∀ (x : M) (n : N), ν (x + n.1) = ν x} := rfl
@[simp, grind =] lemma mem_cosetConstSubspace_iff {N : Submodule R M} {ν : M → ℝ} :
    ν ∈ cosetConstSubspace R N ↔ ∀ (x : M) (n : N), ν (x + n.1) = ν x := Iff.rfl
@[simp, grind =] lemma cosetConstSubspace_bot :
    cosetConstSubspace R (⊥ : Submodule R M) = ⊤ := by
  ext _
  simp only [Submodule.mem_top, iff_true, mem_cosetConstSubspace_iff]
  intro _ n
  have hn : n.1 = 0 := n.2
  rw [hn, add_zero]

theorem cosetConstSubspace_antitone : Antitone (cosetConstSubspace R (M := M)) :=
  fun _ _ h _ hν x n ↦ hν x ⟨n.1, h n.2⟩

theorem cosetConstSubspace_le_cosetConstSubspace {N₁ N₂ : Submodule R M} (h : N₂ ≤ N₁) :
    cosetConstSubspace R N₁ ≤ cosetConstSubspace R N₂ :=
  cosetConstSubspace_antitone h

theorem signedTranslate_mem_cosetConstSubspace {N : Submodule R M} {ν : M → ℝ}
    (hν : ν ∈ cosetConstSubspace R N) (m : M) :
    signedTranslate m ν ∈ cosetConstSubspace R N := fun x n ↦ by
  simp only [signedTranslate_apply]; rw [add_right_comm x n.1 m]; exact hν (x + m) n

/-- The coset-averaging $\mathbb{R}$-linear operator $\mathrm{proj}_N : (M \to \mathbb{R})
\to_{\mathbb{R}} (M \to \mathbb{R})$. -/
noncomputable def cosetAvgProj (N : Submodule R M) : (M → ℝ) →ₗ[ℝ] (M → ℝ) where
  toFun ν x := (Nat.card N : ℝ)⁻¹ * ∑' n : N, ν (x + n.1)
  map_add' μ ν := by
    ext x
    by_cases hfin : Finite N
    · cases nonempty_fintype N
      simp_rw [Pi.add_apply, tsum_fintype, Finset.sum_add_distrib, mul_add]
    · have hinf : Infinite N := not_finite_iff_infinite.mp hfin; simp [Nat.card_eq_zero_of_infinite]
  map_smul' c ν := by
    ext x; simp_rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, tsum_mul_left]; ring

lemma cosetAvgProj_def (N : Submodule R M) (ν : M → ℝ) :
    cosetAvgProj N ν = fun x ↦ (Nat.card N : ℝ)⁻¹ * ∑' n : N, ν (x + n.1) := rfl
@[simp, grind =] lemma cosetAvgProj_apply (N : Submodule R M) (ν : M → ℝ) (x : M) :
    cosetAvgProj N ν x = (Nat.card N : ℝ)⁻¹ * ∑' n : N, ν (x + n.1) := rfl

theorem cosetAvgProj_mem_cosetConstSubspace [Finite M] (N : Submodule R M) (ν : M → ℝ) :
    cosetAvgProj N ν ∈ cosetConstSubspace R N := by
  intro x m
  rw [cosetAvgProj_apply, cosetAvgProj_apply]
  congr 1
  cases nonempty_fintype N
  rw [tsum_fintype, tsum_fintype]
  let e : N ≃ N :=
    { toFun := fun n ↦ ⟨n.1 + m.1, N.add_mem n.2 m.2⟩
      invFun := fun n ↦ ⟨n.1 + -m.1, N.add_mem n.2 (neg_mem_submodule_of_finite N m.2)⟩
      left_inv := fun n ↦ Subtype.ext (add_neg_cancel_right n.1 m.1)
      right_inv := fun n ↦ Subtype.ext (neg_add_cancel_right n.1 m.1) }
  exact Fintype.sum_equiv e (fun n ↦ ν (x + m.1 + n.1)) (fun n ↦ ν (x + n.1)) fun n ↦ by
    change ν (x + m.1 + n.1) = ν (x + (n.1 + m.1))
    rw [add_comm n.1 m.1, add_assoc]

@[simp, grind =]
theorem cosetAvgProj_signedTranslate (N : Submodule R M) (m : M) (ν : M → ℝ) :
    cosetAvgProj N (signedTranslate m ν) = signedTranslate m (cosetAvgProj N ν) := by
  ext x; simp only [cosetAvgProj_apply, signedTranslate_apply]
  congr 1; exact tsum_congr fun n ↦ by rw [add_right_comm x n.1 m]

theorem cosetAvgProj_eq_self_of_mem_cosetConstSubspace [Finite M] {N : Submodule R M} {ν : M → ℝ}
    (hν : ν ∈ cosetConstSubspace R N) :
    cosetAvgProj N ν = ν := by
  ext x; cases nonempty_fintype N
  have hcard : (Nat.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [cosetAvgProj_apply, tsum_fintype]
  simp_rw [hν x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    inv_mul_cancel_left₀ hcard]

theorem signedInner_cosetAvgProj_left [Finite M] (N : Submodule R M) (μ ν : M → ℝ) :
    signedInner (cosetAvgProj N μ) ν = signedInner μ (cosetAvgProj N ν) := by
  classical
  cases nonempty_fintype M
  cases nonempty_fintype N
  simp_rw [signedInner_eq_sum, cosetAvgProj_apply, tsum_fintype, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  let eneg : N ≃ N :=
    { toFun := fun n ↦ ⟨-n.1, neg_mem_submodule_of_finite N n.2⟩
      invFun := fun n ↦ ⟨-n.1, neg_mem_submodule_of_finite N n.2⟩
      left_inv := fun n ↦ Subtype.ext (neg_neg n.1)
      right_inv := fun n ↦ Subtype.ext (neg_neg n.1) }
  rw [← Fintype.sum_equiv eneg (fun n ↦ ∑ x : M, μ x * ((Nat.card N : ℝ)⁻¹ * ν (x + (eneg n).1)))
    (fun n ↦ ∑ x : M, μ x * ((Nat.card N : ℝ)⁻¹ * ν (x + n.1))) (fun _ ↦ rfl)]
  have h2 : (∑ n : N, ∑ x : M, μ x * ((Nat.card N : ℝ)⁻¹ * ν (x + (eneg n).1))) =
      ∑ n : N, ∑ x : M, (Nat.card N : ℝ)⁻¹ * μ (x + n.1) * ν x := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    refine (Fintype.sum_equiv (Equiv.addRight n.1) _ _ fun x ↦ ?_).symm
    change (Nat.card N : ℝ)⁻¹ * μ (x + n.1) * ν x =
      μ (x + n.1) * ((Nat.card N : ℝ)⁻¹ * ν (x + n.1 + -n.1))
    rw [add_neg_cancel_right]
    ring
  exact h2.symm

@[simp, grind =]
theorem cosetAvgProj_cosetAvgProj [Finite M] (N₁ N₂ : Submodule R M) (ν : M → ℝ) :
    cosetAvgProj N₁ (cosetAvgProj N₂ ν) = cosetAvgProj (N₁ ⊔ N₂) ν := by
  classical
  cases nonempty_fintype M
  cases nonempty_fintype N₁
  cases nonempty_fintype N₂
  cases nonempty_fintype (N₁ ⊔ N₂ : Submodule R M)
  let φ : N₁ × N₂ →ₗ[R] (N₁ ⊔ N₂ : Submodule R M) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun r p ↦ Subtype.ext (by simp [smul_add]) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩), rfl⟩
  cases nonempty_fintype (LinearMap.ker φ)
  have hfiber : ∀ g : (N₁ ⊔ N₂ : Submodule R M) → ℝ,
      (∑ p : N₁ × N₂, g (φ p)) =
        (Fintype.card (LinearMap.ker φ) : ℝ) * ∑ z : (N₁ ⊔ N₂ : Submodule R M), g z := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (fun p _ ↦ Finset.mem_univ (φ p)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    obtain ⟨p₀, rfl⟩ := hsurj z
    have hcard : (Finset.univ.filter fun p : N₁ × N₂ ↦ φ p = φ p₀).card =
        Fintype.card (LinearMap.ker φ) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun p ↦ ⟨(⟨p.1.1.1 - p₀.1.1, by
              rw [sub_eq_add_neg]
              exact N₁.add_mem p.1.1.2 (neg_mem_submodule_of_finite N₁ p₀.1.2)⟩,
            ⟨p.1.2.1 - p₀.2.1, by
              rw [sub_eq_add_neg]
              exact N₂.add_mem p.1.2.2 (neg_mem_submodule_of_finite N₂ p₀.2.2)⟩), by
            have hp : φ p.1 = φ p₀ := (Finset.mem_filter.mp p.2).2
            rw [LinearMap.mem_ker]
            exact Subtype.ext <| by
              have hp' := congr_arg Subtype.val hp
              simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero] at hp' ⊢
              rw [sub_add_sub_comm, hp', sub_self]⟩
          invFun := fun k ↦ ⟨(p₀.1 + k.1.1, p₀.2 + k.1.2), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Subtype.ext <| by
              have hk := congr_arg Subtype.val (LinearMap.mem_ker.mp k.2)
              simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero] at hk ⊢
              change (p₀.1.1 + k.1.1.1) + (p₀.2.1 + k.1.2.1) = p₀.1.1 + p₀.2.1
              rw [add_add_add_comm, hk, add_zero]⟩⟩
          left_inv := fun p ↦ Subtype.ext (Prod.ext (Subtype.ext (add_sub_cancel p₀.1.1 p.1.1.1))
            (Subtype.ext (add_sub_cancel p₀.2.1 p.1.2.1)))
          right_inv := fun k ↦ Subtype.ext (Prod.ext
            (Subtype.ext (add_sub_cancel_left p₀.1.1 k.1.1.1))
            (Subtype.ext (add_sub_cancel_left p₀.2.1 k.1.2.1))) }
    have hconst : (∑ p ∈ Finset.univ.filter (fun p : N₁ × N₂ ↦ φ p = φ p₀), g (φ p)) =
        ∑ _ ∈ Finset.univ.filter (fun p : N₁ × N₂ ↦ φ p = φ p₀), g (φ p₀) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  have hcards := hfiber (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at hcards
  have hcards' : (Nat.card N₁ : ℝ) * (Nat.card N₂ : ℝ) =
      (Nat.card (LinearMap.ker φ) : ℝ) * (Nat.card (N₁ ⊔ N₂ : Submodule R M) : ℝ) := by
    simpa [Nat.card_prod, Nat.cast_mul] using hcards
  ext x
  simp only [cosetAvgProj_apply, tsum_fintype, ← Finset.mul_sum]
  have hsum := hfiber (fun z ↦ ν (x + z.1))
  rw [Fintype.sum_prod_type] at hsum
  have hsum' : (∑ n₁ : N₁, ∑ n₂ : N₂, ν (x + n₁.1 + n₂.1)) =
      (Nat.card (LinearMap.ker φ) : ℝ) * ∑ z : (N₁ ⊔ N₂ : Submodule R M), ν (x + z.1) := by
    rw [Nat.card_eq_fintype_card, ← hsum]
    exact Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ by simp [φ, add_assoc]
  rw [← mul_assoc, hsum']
  have hker_ne : (Nat.card (LinearMap.ker φ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsup_ne : (Nat.card (N₁ ⊔ N₂ : Submodule R M) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hN₁_ne : (Nat.card N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hN₂_ne : (Nat.card N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hinv_eq : (Nat.card N₁ : ℝ)⁻¹ * (Nat.card N₂ : ℝ)⁻¹ * (Nat.card (LinearMap.ker φ) : ℝ) =
      (Nat.card (N₁ ⊔ N₂ : Submodule R M) : ℝ)⁻¹ := by
    field_simp; linarith [hcards']
  rw [← mul_assoc, hinv_eq]

@[grind =] lemma cosetAvgProj_idem [Finite M] (N : Submodule R M) (ν : M → ℝ) :
    cosetAvgProj N (cosetAvgProj N ν) = cosetAvgProj N ν := by
  rw [cosetAvgProj_cosetAvgProj, sup_idem]

theorem mem_ker_cosetAvgProj_iff [Finite M] {N : Submodule R M} {ν : M → ℝ} :
    ν ∈ LinearMap.ker (cosetAvgProj N) ↔
      ∀ μ ∈ cosetConstSubspace R N, signedInner ν μ = 0 := by
  rw [LinearMap.mem_ker]; refine ⟨fun h μ hμ ↦ ?_, fun h ↦ ?_⟩
  · rw [← cosetAvgProj_eq_self_of_mem_cosetConstSubspace hμ, ← signedInner_cosetAvgProj_left, h,
      signedInner_zero_left]
  · have hself := h (cosetAvgProj N ν) (cosetAvgProj_mem_cosetConstSubspace N ν)
    have h2 : signedInner (cosetAvgProj N ν) (cosetAvgProj N ν) = 0 := by
      rw [signedInner_cosetAvgProj_left, cosetAvgProj_idem]
      exact hself
    exact signedInner_self_eq_zero_iff.mp h2

end SemiringCoset

section RingCoset

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

lemma mem_cosetConstSubspace_iff_mkQ {N : Submodule R M} {ν : M → ℝ} :
    ν ∈ cosetConstSubspace R N ↔ ∀ x y : M, N.mkQ x = N.mkQ y → ν x = ν y := by
  rw [mem_cosetConstSubspace_iff]; refine ⟨fun h x y hxy ↦ ?_, fun h x n ↦ h (x + n.1) x ?_⟩
  · have hsub : y - x ∈ N := by rw [← Submodule.Quotient.eq]; exact hxy.symm
    have hy : y = x + (y - x) := (add_sub_cancel x y).symm
    rw [hy]; exact (h x ⟨y - x, hsub⟩).symm
  · rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, add_sub_cancel_left]
    exact n.2

variable (R) in
/-- Pullback $\mathbb{R}$-linear equivalence $((M / N) \to \mathbb{R}) \simeq_{\mathbb{R}}
\mathcal{P}(M, N)$. -/
def cosetConstPullbackEquiv (N : Submodule R M) :
    ((M ⧸ N) → ℝ) ≃ₗ[ℝ] cosetConstSubspace R N where
  toFun μ := ⟨μ ∘ N.mkQ, fun x n ↦ by
    simp only [Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_add]
    rw [(Submodule.Quotient.mk_eq_zero N).mpr n.2, add_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ν := fun q ↦ Quotient.liftOn' q ν.1 fun x y hxy ↦
    (mem_cosetConstSubspace_iff_mkQ.mp ν.2) x y (Quotient.sound' hxy)
  left_inv μ := by ext q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q; rfl
  right_inv ν := by ext x; rfl

@[simp, grind =] lemma cosetConstPullbackEquiv_apply (N : Submodule R M) (μ : (M ⧸ N) → ℝ)
    (x : M) : (cosetConstPullbackEquiv R N μ).1 x = μ (N.mkQ x) := rfl
lemma cosetConstPullbackEquiv_symm_apply (N : Submodule R M)
    (ν : cosetConstSubspace R N) (x : M) :
    (cosetConstPullbackEquiv R N).symm ν (N.mkQ x) = ν.1 x := rfl

private def fiberMkQEquiv (N : Submodule R M) (x : M) :
    N ≃ {y : M // N.mkQ y = N.mkQ x} where
  toFun n := ⟨x + n.1, by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, add_sub_cancel_left]
    exact n.2⟩
  invFun y := ⟨y.1 - x, by
    have h : N.mkQ (y.1 - x) = 0 := by rw [map_sub, y.2, sub_self]
    exact (Submodule.Quotient.mk_eq_zero N).mp h⟩
  left_inv n := Subtype.ext (add_sub_cancel_left x n.1)
  right_inv y := Subtype.ext (add_sub_cancel x y.1)

lemma signedModSubmodule_mkQ_apply (N : Submodule R M) (ν : M → ℝ) (x : M) :
    signedModSubmodule N ν (N.mkQ x) = ∑' n : N, ν (x + n.1) := by
  rw [signedModSubmodule_apply, ← (fiberMkQEquiv N x).tsum_eq]; rfl

theorem signedModSubmodule_of_mem_cosetConstSubspace [Finite M] {N : Submodule R M} {ν : M → ℝ}
    (hν : ν ∈ cosetConstSubspace R N) (x : M) :
    signedModSubmodule N ν (N.mkQ x) = (Nat.card N : ℝ) * ν x := by
  cases nonempty_fintype N
  rw [signedModSubmodule_mkQ_apply, tsum_fintype]
  simp_rw [hν x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

variable (R) in
/-- Pushforward $\mathbb{R}$-linear equivalence $\mathcal{P}(M, N) \simeq_{\mathbb{R}}
((M / N) \to \mathbb{R})$ on a finite module $M$. -/
noncomputable def cosetConstPushforwardEquiv [Finite M] (N : Submodule R M) :
    cosetConstSubspace R N ≃ₗ[ℝ] ((M ⧸ N) → ℝ) where
  toFun ν := signedModSubmodule N ν.1
  map_add' μ ν := signedPushforward_add N.mkQ μ.1 ν.1
  map_smul' c ν := signedPushforward_smul N.mkQ c ν.1
  invFun μ := (Nat.card N : ℝ)⁻¹ • cosetConstPullbackEquiv R N μ
  left_inv ν := by
    ext x
    have hcard : (Nat.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    change (Nat.card N : ℝ)⁻¹ * signedModSubmodule N ν.1 (N.mkQ x) = ν.1 x
    rw [signedModSubmodule_of_mem_cosetConstSubspace ν.2, inv_mul_cancel_left₀ hcard]
  right_inv μ := by
    ext q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    have hcard : (Nat.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hmem := ((Nat.card N : ℝ)⁻¹ • cosetConstPullbackEquiv R N μ).2
    change signedModSubmodule N
      (((Nat.card N : ℝ)⁻¹ • cosetConstPullbackEquiv R N μ).1) (N.mkQ x) = μ (N.mkQ x)
    rw [signedModSubmodule_of_mem_cosetConstSubspace hmem]
    simp [mul_inv_cancel_left₀ hcard]

@[simp, grind =] lemma cosetConstPushforwardEquiv_apply [Finite M] (N : Submodule R M)
    (ν : cosetConstSubspace R N) :
    cosetConstPushforwardEquiv R N ν = signedModSubmodule N ν.1 := rfl
@[simp, grind =] lemma cosetConstPushforwardEquiv_symm_apply [Finite M] (N : Submodule R M)
    (μ : (M ⧸ N) → ℝ) (x : M) :
    ((cosetConstPushforwardEquiv R N).symm μ).1 x = (Nat.card N : ℝ)⁻¹ * μ (N.mkQ x) := rfl

theorem signedL1Norm_signedModSubmodule_of_mem_cosetConstSubspace [Finite M] {N : Submodule R M}
    {ν : M → ℝ} (hν : ν ∈ cosetConstSubspace R N) :
    signedL1Norm (signedModSubmodule N ν) = signedL1Norm ν := by
  rw [signedL1Norm_def, signedL1Norm_def, ← tsum_fiber_eq N.mkQ (fun x ↦ |ν x|)]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
  change |signedModSubmodule N ν (N.mkQ x)| =
    ∑' y : {y : M // N.mkQ y = N.mkQ x}, |ν y.1|
  rw [signedModSubmodule_of_mem_cosetConstSubspace hν, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (Nat.card N)),
    ← (fiberMkQEquiv N x).tsum_eq (fun y : {y : M // N.mkQ y = N.mkQ x} ↦ |ν y.1|)]
  cases nonempty_fintype N; rw [tsum_fintype]
  simp_rw [fiberMkQEquiv, Equiv.coe_fn_mk, hν x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

theorem signedInner_signedModSubmodule_of_mem_cosetConstSubspace [Finite M] {N : Submodule R M}
    {μ ν : M → ℝ} (hν : ν ∈ cosetConstSubspace R N) :
    signedInner (signedModSubmodule N μ) (signedModSubmodule N ν) =
      (Nat.card N : ℝ) * signedInner μ ν := by
  rw [signedModSubmodule_def, signedInner_signedPushforward_left]
  have hcomp : (signedModSubmodule N ν ∘ N.mkQ) = (Nat.card N : ℝ) • ν := by
    ext x
    change signedModSubmodule N ν (N.mkQ x) = (Nat.card N : ℝ) * ν x
    exact signedModSubmodule_of_mem_cosetConstSubspace hν x
  rw [hcomp, signedInner_smul_right]

lemma cosetAvgProj_eq_inv_card_mul_signedModSubmodule (N : Submodule R M) (ν : M → ℝ) (x : M) :
    cosetAvgProj N ν x = (Nat.card N : ℝ)⁻¹ * signedModSubmodule N ν (N.mkQ x) := by
  rw [cosetAvgProj_apply, signedModSubmodule_mkQ_apply]

@[simp, grind =]
theorem signedModSubmodule_cosetAvgProj [Finite M] (N : Submodule R M) (ν : M → ℝ) :
    signedModSubmodule N (cosetAvgProj N ν) = signedModSubmodule N ν := by
  ext q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
  have hcard : (Nat.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  change signedModSubmodule N (cosetAvgProj N ν) (N.mkQ x) = signedModSubmodule N ν (N.mkQ x)
  rw [signedModSubmodule_of_mem_cosetConstSubspace (cosetAvgProj_mem_cosetConstSubspace N ν),
    cosetAvgProj_eq_inv_card_mul_signedModSubmodule, mul_inv_cancel_left₀ hcard]

lemma mem_ker_cosetAvgProj_iff_signedModSubmodule_eq_zero [Finite M] {N : Submodule R M}
    {ν : M → ℝ} :
    ν ∈ LinearMap.ker (cosetAvgProj N) ↔ signedModSubmodule N ν = 0 := by
  rw [LinearMap.mem_ker]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← signedModSubmodule_cosetAvgProj, h, signedModSubmodule_def, signedPushforward_zero]
  · ext x; change cosetAvgProj N ν x = 0
    rw [cosetAvgProj_eq_inv_card_mul_signedModSubmodule, h, Pi.zero_apply, mul_zero]

end RingCoset

end CosetConstAndAvgProj

end Papers.arxiv_2601_10821
