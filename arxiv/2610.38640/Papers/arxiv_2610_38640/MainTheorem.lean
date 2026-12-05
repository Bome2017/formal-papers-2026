module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Transfer kernels and
   the Schur multiplier", arXiv:2610.38640v1, https://arxiv.org/abs/2610.38640. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38640.SpecificTwoGroups
public import Papers.arxiv_2610_38640.TransferHomology

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Main Theorems: Transfer Formula, Exact Sequence, and Schur Multiplier Bounds

Formalization of the main group-theoretic and homological results of Franz Lemmermeyer's
*"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`):

* **Section 1**: Explicit right-coset transfer formula (`verHom_of_rightCoset`,
  `verHom_of_rightCoset_of_bijective`, `bijective_perm_of_rightCoset`,
  `commutator_le_ker_transfer`).
* **Section 5 (Proposition 10)**: Abelianization commutator identification
  $G' = (\mathrm{of}_H)^{-1}((\tau - 1)A)$ (`commutator_eq_preimage_range_abConjSubId`,
  `commutator_eq_preimage_range_tauSubId`) and counting formula $|G/G'| = |G/H| \cdot |A^\tau|$
  (`prop_countp`, `prop_countp_type`).
* **Section 5 (Theorem 7)**: Four-term exact sequence (`theorem_thmp_exact_sequence`) and
  exact transfer kernel formula $|\ker \mathrm{Ver}| = (G : H) \cdot
  |\mathrm{coker}(M(H) \to M(G))|$ (`theorem_thmp_type`, transported to any universe `Type u` in
  `theorem_thmp`), together with the $p$-group specialization (`theorem_thmp_pgroup`).
* **Section 5 (Corollary 8)**: Divisibility, upper bound, and surjectivity criteria for
  $|\ker \mathrm{Ver}|$ (`corollary_main_a`, `corollary_main_b`, `corollary_main_c`,
  `corollary_main_c_trivial`).
* **Section 3 (Theorem 2, Conjecture 2, Conjecture 1)**: Transfer kernel bound
  $|\ker \mathrm{Ver}| \le p \cdot |M(G)|$ for finite $p$-groups and index-$p$ subgroups
  (`normal_of_isPGroup_of_index_eq_prime`, `theorem_TM`, `conjecture_Con2`, `group_conjecture_1`).

## Source correspondence (`transfer_final.tex`)

* Section 1 (`lines 112–120`): `finiteIndex_of_bijective_rightCoset`,
  `bijective_perm_of_rightCoset`, `verHom_of_rightCoset`, `verHom_of_rightCoset_of_bijective`,
  `commutator_le_ker_transfer`.
* Section 5, Proposition 10 (`lines 617–648`): `abConjEnd`, `abConjSubIdEnd`,
  `commutator_eq_preimage_range_abConjSubId`, `commutator_eq_preimage_range_tauSubId`,
  `prop_countp`, `prop_countp_type`.
* Section 5, Theorem 7 (`lines 464–473`, `607–659`):
  `theorem_thmp_exact_sequence`, `theorem_thmp_type`, `natCard_ker_verHom_congr`,
  `cokerSchurMultiplier_congr`, `theorem_thmp`, `theorem_thmp_pgroup`.
* Section 5, Corollary 8 (`lines 475–488`): `corollary_main_a`,
  `corollary_main_b`, `corollary_main_c`, `corollary_main_c_trivial`.
* Section 3, Theorem 2, Conjecture 2, and Conjecture 1 (`lines 267–296`):
  `normal_of_isPGroup_of_index_eq_prime`, `theorem_TM`, `conjecture_Con2`, `group_conjecture_1`.
-/

public section

namespace Papers.arxiv_2610_38640

open Subgroup
open scoped commutatorElement

universe u v

/-! ## 1. Explicit Right-Coset Formula for the Transfer Map -/

section RightCosetTransfer

/-- If `ι` is finite and `i ↦ Quotient.mk (QuotientGroup.rightRel H) (r i)` is bijective,
then `H` has finite index in `G`. -/
theorem finiteIndex_of_bijective_rightCoset {G : Type*} [Group G] (H : Subgroup G)
    {ι : Type*} [Finite ι] (r : ι → G)
    (hr : Function.Bijective fun i ↦ Quotient.mk (QuotientGroup.rightRel H) (r i)) :
    H.FiniteIndex := by
  have hbij : Function.Bijective fun i ↦ (((r i)⁻¹ : G) : G ⧸ H) :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).bijective.comp hr
  have _ : Finite (G ⧸ H) := Finite.of_surjective _ hbij.2
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma bijective_inv_leftCoset_of_rightCoset {G : Type*} [Group G] (H : Subgroup G)
    {ι : Type*} (r : ι → G)
    (hr : Function.Bijective fun i ↦ Quotient.mk (QuotientGroup.rightRel H) (r i)) :
    Function.Bijective fun i ↦ (((r i)⁻¹ : G) : G ⧸ H) :=
  (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).bijective.comp hr

private lemma leftCoset_inv_shift {G : Type*} [Group G] {H : Subgroup G} {ι : Type*}
    (r : ι → G) {g : G} (σ : ι → ι) (h : ι → H) (hrel : ∀ i, r i * g = (h i : G) * r (σ i))
    (i : ι) :
    (((r (σ i))⁻¹ : G) : G ⧸ H) = (g⁻¹ * (r i)⁻¹ : G) := by
  apply QuotientGroup.eq.mpr
  have hmem : ((r (σ i))⁻¹)⁻¹ * (g⁻¹ * (r i)⁻¹) = (h i : G)⁻¹ := by
    rw [inv_inv, ← mul_inv_rev, hrel i]; group
  rw [hmem]
  exact H.inv_mem (h i).2

/-- In the right-coset presentation $r_i g = h_i r_{\sigma(i)}$, the map $\sigma$ is a
permutation of the index set. -/
theorem bijective_perm_of_rightCoset {G : Type*} [Group G] (H : Subgroup G)
    {ι : Type*} [Finite ι] (r : ι → G)
    (hr : Function.Bijective fun i ↦ Quotient.mk (QuotientGroup.rightRel H) (r i))
    {g : G} (σ : ι → ι) (h : ι → H) (hrel : ∀ i, r i * g = (h i : G) * r (σ i)) :
    Function.Bijective σ := by
  let _ := Fintype.ofFinite ι
  have hf := bijective_inv_leftCoset_of_rightCoset H r hr
  refine (Fintype.bijective_iff_injective_and_card σ).mpr ⟨fun i j hij ↦ hf.1 ?_, rfl⟩
  have heq : (((r (σ i))⁻¹ : G) : G ⧸ H) = (((r (σ j))⁻¹ : G) : G ⧸ H) := by rw [hij]
  rw [leftCoset_inv_shift r σ h hrel i, leftCoset_inv_shift r σ h hrel j] at heq
  simpa using congrArg (g • ·) heq

/-- Right-coset transfer formula: given right-coset representatives $r_i$ for $H$
and relations $r_i g = h_i r_{\sigma(i)}$ ($h_i \in H$),
$$\mathrm{Ver}_H(\bar g) = \prod_{i} \overline{h_i}.$$ -/
theorem verHom_of_rightCoset {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    {ι : Type*} [Fintype ι] (r : ι → G)
    (hr : Function.Bijective fun i ↦ Quotient.mk (QuotientGroup.rightRel H) (r i))
    {g : G} (σ : ι → ι) (h : ι → H) (hrel : ∀ i, r i * g = (h i : G) * r (σ i)) :
    verHom H (Group.Abelianization.of g) = ∏ i, Group.Abelianization.of (h i) := by
  have hf := bijective_inv_leftCoset_of_rightCoset H r hr
  have hinv : verHom H (Group.Abelianization.of g⁻¹) = ∏ i, Group.Abelianization.of (h i)⁻¹ := by
    rw [verHom_of, MonoidHom.transfer_eq_prod_of_bijective
      (Group.Abelianization.of : H →* Group.Abelianization H) (fun i ↦ (r i)⁻¹) hf g⁻¹ σ
      (leftCoset_inv_shift r σ h hrel)]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg Group.Abelianization.of (Subtype.ext ?_)
    change ((r (σ i))⁻¹)⁻¹ * (g⁻¹ * (r i)⁻¹) = (h i : G)⁻¹
    rw [inv_inv, ← mul_inv_rev, hrel i]; group
  rw [map_inv, map_inv] at hinv
  have hinv' : (verHom H (Group.Abelianization.of g))⁻¹ =
    (∏ i, Group.Abelianization.of (h i))⁻¹ := by
    rw [hinv]; simp_rw [map_inv, Finset.prod_inv_distrib]
  exact inv_inj.mp hinv'

/-- Right-coset transfer formula deriving `H.FiniteIndex` from the finite coset bijection. -/
theorem verHom_of_rightCoset_of_bijective {G : Type*} [Group G] (H : Subgroup G)
    {ι : Type*} [Fintype ι] (r : ι → G)
    (hr : Function.Bijective fun i ↦ Quotient.mk (QuotientGroup.rightRel H) (r i))
    {g : G} (σ : ι → ι) (h : ι → H) (hrel : ∀ i, r i * g = (h i : G) * r (σ i)) :
    let _ : H.FiniteIndex := finiteIndex_of_bijective_rightCoset H r hr
    verHom H (Group.Abelianization.of g) = ∏ i, Group.Abelianization.of (h i) := by
  let _ : H.FiniteIndex := finiteIndex_of_bijective_rightCoset H r hr
  exact verHom_of_rightCoset H r hr σ h hrel

/-- The kernel of the transfer homomorphism $G \to H/H'$ contains the commutator subgroup $G'$. -/
theorem commutator_le_ker_transfer {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    commutator G ≤
      (MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H)).ker :=
  Group.Abelianization.commutator_le_ker _

end RightCosetTransfer

/-! ## 2. Commutator Subgroup Identification and Index Formula (Proposition 10) -/

section CountP

/-- Conjugation automorphism $\tau : \bar h \mapsto \overline{t^{-1} h t}$ on
`Additive (Abelianization H)` in any universe. -/
@[expose] noncomputable def abConjEnd {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (t : G) : Additive (Group.Abelianization H) →ₗ[ℤ] Additive (Group.Abelianization H) :=
  (Group.Abelianization.map (MulAut.conjNormal t⁻¹).toMonoidHom).toAdditive.toIntLinearMap

/-- Defining expression for `abConjEnd`. -/
theorem abConjEnd_def {G : Type u} [Group G] (H : Subgroup G) [H.Normal] (t : G) :
    abConjEnd H t =
      (Group.Abelianization.map (MulAut.conjNormal t⁻¹).toMonoidHom).toAdditive.toIntLinearMap :=
        rfl

@[simp, grind =]
theorem abConjEnd_of {G : Type u} [Group G] (H : Subgroup G) [H.Normal] (t : G) (h : H) :
    abConjEnd H t (Additive.ofMul (Group.Abelianization.of h)) =
      Additive.ofMul (Group.Abelianization.of (MulAut.conjNormal t⁻¹ h)) := rfl

/-- Endomorphism $\tau - 1$ on `Additive (Abelianization H)` in any universe. -/
@[expose] noncomputable def abConjSubIdEnd {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (t : G) : Additive (Group.Abelianization H) →ₗ[ℤ] Additive (Group.Abelianization H) :=
  abConjEnd H t - LinearMap.id

/-- Defining expression for `abConjSubIdEnd`. -/
theorem abConjSubIdEnd_def {G : Type u} [Group G] (H : Subgroup G) [H.Normal] (t : G) :
    abConjSubIdEnd H t = abConjEnd H t - LinearMap.id := rfl

@[simp, grind =]
theorem abConjSubIdEnd_of {G : Type u} [Group G] (H : Subgroup G) [H.Normal] (t : G) (h : H) :
    abConjSubIdEnd H t (Additive.ofMul (Group.Abelianization.of h)) =
      Additive.ofMul (Group.Abelianization.of (MulAut.conjNormal t⁻¹ h * h⁻¹)) := by
  change abConjEnd H t (Additive.ofMul (Group.Abelianization.of h)) -
    Additive.ofMul (Group.Abelianization.of h) = _
  rw [abConjEnd_of, ← ofMul_div, div_eq_mul_inv, ← map_inv, ← map_mul]

private lemma abelianization_of_surjective (G : Type*) [Group G] :
    Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
  QuotientGroup.mk_surjective

private lemma abConjEnd_eq_tauLinEnd {G : Type} [Group G] (H : Subgroup G) [H.Normal] (t : G) :
    abConjEnd H t = tauLinEnd H t := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨h, rfl⟩ := abelianization_of_surjective H y
  rw [abConjEnd_of, tauLinEnd_of]
  congr 2
  exact Subtype.ext (by simp)

private lemma abConjSubIdEnd_eq_tauSubIdLinEnd {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    (t : G) : abConjSubIdEnd H t = tauSubIdLinEnd H t := by
  change abConjEnd H t - LinearMap.id = tauLinEnd H t - LinearMap.id
  rw [abConjEnd_eq_tauLinEnd]

private noncomputable def preimageRangeSubgroup {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (t : G) : Subgroup G :=
  ((LinearMap.range (abConjSubIdEnd H t)).toAddSubgroup.toSubgroup.comap
    (Group.Abelianization.of : H →* Group.Abelianization H)).map H.subtype

private lemma mem_preimageRangeSubgroup {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (t : G) (x : G) :
    x ∈ preimageRangeSubgroup H t ↔
      ∃ hx : x ∈ H, Additive.ofMul (Group.Abelianization.of (⟨x, hx⟩ : H)) ∈
        LinearMap.range (abConjSubIdEnd H t) := by
  rw [preimageRangeSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h.2, hh⟩
  · rintro ⟨hx, hmem⟩
    exact ⟨⟨x, hx⟩, hmem, rfl⟩

private lemma preimageRangeSubgroup_le_commutator {G : Type u} [Group G] (H : Subgroup G)
    [H.Normal] (t : G) : preimageRangeSubgroup H t ≤ commutator G := by
  have hcomm_sub : (commutator H).map H.subtype ≤ commutator G :=
    Subgroup.map_le_iff_le_comap.mpr <| by
      rw [_root_.commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (a : G))
        (Subgroup.mem_top (b : G))
  intro x hx
  obtain ⟨hxH, k, hk⟩ := (mem_preimageRangeSubgroup H t x).mp hx
  obtain ⟨u, rfl⟩ := Additive.ofMul.surjective k
  obtain ⟨y, rfl⟩ := abelianization_of_surjective H u
  rw [abConjSubIdEnd_of] at hk
  have hq : Group.Abelianization.of (⟨x, hxH⟩ * (MulAut.conjNormal t⁻¹ y * y⁻¹)⁻¹ : H) = 1 := by
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.mpr (Additive.ofMul.injective hk.symm)
  have hmemH : (⟨x, hxH⟩ * (MulAut.conjNormal t⁻¹ y * y⁻¹)⁻¹ : H) ∈ commutator H :=
    (Group.Abelianization.ker_of H) ▸ hq
  have h1 : (H.subtype (⟨x, hxH⟩ * (MulAut.conjNormal t⁻¹ y * y⁻¹)⁻¹ : H)) ∈ commutator G :=
    hcomm_sub ⟨_, hmemH, rfl⟩
  have h2 : t⁻¹ * (y : G) * t * (y : G)⁻¹ ∈ commutator G := by
    rw [show t⁻¹ * (y : G) * t * (y : G)⁻¹ = ⁅t⁻¹, (y : G)⁆ by rw [commutatorElement_def]; group]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hx_eq : x = H.subtype (⟨x, hxH⟩ * (MulAut.conjNormal t⁻¹ y * y⁻¹)⁻¹ : H) *
      (t⁻¹ * (y : G) * t * (y : G)⁻¹) := by
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv,
      MulAut.conjNormal_apply, inv_inv]
    group
  rw [hx_eq]
  exact Subgroup.mul_mem _ h1 h2

private lemma normal_preimageRangeSubgroup {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (t : G) (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    (preimageRangeSubgroup H t).Normal := by
  let L := preimageRangeSubgroup H t
  let ψT : Additive (Group.Abelianization H) →ₗ[ℤ] Additive (Group.Abelianization H) :=
    (Group.Abelianization.map (MulAut.conjNormal t).toMonoidHom).toAdditive.toIntLinearMap
  have hψT_comm : ψT ∘ₗ abConjEnd H t = LinearMap.id ∧ abConjEnd H t ∘ₗ ψT = LinearMap.id := by
    constructor <;> refine LinearMap.ext fun z ↦ ?_ <;>
    · obtain ⟨u, rfl⟩ := Additive.ofMul.surjective z
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective u
      change Additive.ofMul (Group.Abelianization.of _) = Additive.ofMul (Group.Abelianization.of h)
      congr 2; apply Subtype.ext; simp
  have hconjT : ∀ x ∈ L, t * x * t⁻¹ ∈ L := by
    intro x hx
    obtain ⟨hxH, y, hy⟩ := (mem_preimageRangeSubgroup H t x).mp hx
    refine (mem_preimageRangeSubgroup H t _).mpr ⟨‹H.Normal›.conj_mem x hxH t, ψT y, ?_⟩
    have hcomm : ψT ∘ₗ abConjSubIdEnd H t = abConjSubIdEnd H t ∘ₗ ψT := by
      ext z
      change ψT (abConjEnd H t z - z) = abConjEnd H t (ψT z) - ψT z
      rw [map_sub, ← LinearMap.comp_apply, hψT_comm.1, ← LinearMap.comp_apply, hψT_comm.2,
        LinearMap.id_apply]
    rw [← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply, hy]
    rfl
  have hconjTinv : ∀ x ∈ L, t⁻¹ * x * t ∈ L := by
    intro x hx
    obtain ⟨hxH, y, hy⟩ := (mem_preimageRangeSubgroup H t x).mp hx
    refine (mem_preimageRangeSubgroup H t _).mpr ⟨‹H.Normal›.conj_mem' x hxH t,
      abConjEnd H t y, ?_⟩
    have hcomm : abConjEnd H t (abConjSubIdEnd H t y) = abConjSubIdEnd H t (abConjEnd H t y) := by
      change abConjEnd H t (abConjEnd H t y - y) = abConjEnd H t (abConjEnd H t y) - abConjEnd H t y
      rw [map_sub]
    rw [← hcomm, hy, abConjEnd_of]; congr 2; apply Subtype.ext; simp
  have hconjH : ∀ {h₀ : G}, h₀ ∈ H → ∀ x ∈ L, h₀ * x * h₀⁻¹ ∈ L := by
    intro h₀ hh₀ x hx
    obtain ⟨hxH, y, hy⟩ := (mem_preimageRangeSubgroup H t x).mp hx
    refine (mem_preimageRangeSubgroup H t _).mpr ⟨‹H.Normal›.conj_mem x hxH h₀, y, ?_⟩
    have heq : Group.Abelianization.of (⟨h₀ * x * h₀⁻¹, ‹H.Normal›.conj_mem x hxH h₀⟩ : H) =
        Group.Abelianization.of ⟨x, hxH⟩ := by
      let a : H := ⟨h₀, hh₀⟩; let b : H := ⟨x, hxH⟩
      have hab : (⟨h₀ * x * h₀⁻¹, ‹H.Normal›.conj_mem x hxH h₀⟩ : H) = a * b * a⁻¹ :=
        Subtype.ext rfl
      rw [hab, map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of a),
        mul_inv_cancel_right]
    rw [heq, hy]
  have hconjZpow (m : ℤ) : ∀ x ∈ L, t ^ m * x * (t ^ m)⁻¹ ∈ L := by
    induction m using Int.induction_on with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have hstep : t ^ ((k : ℤ) + 1) * x * (t ^ ((k : ℤ) + 1))⁻¹ =
          t * (t ^ (k : ℤ) * x * (t ^ (k : ℤ))⁻¹) * t⁻¹ := by
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; group
      rw [hstep]
      exact hconjT _ (ih x hx)
    | pred k ih =>
      intro x hx
      have hstep : t ^ (-(k : ℤ) - 1) * x * (t ^ (-(k : ℤ) - 1))⁻¹ =
          t⁻¹ * (t ^ (-(k : ℤ)) * x * (t ^ (-(k : ℤ)))⁻¹) * t := by
        rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one]; group
      rw [hstep]
      exact hconjTinv _ (ih x hx)
  refine ⟨fun x hx g ↦ ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (g : G ⧸ H))
  have hh₀ : (t ^ m)⁻¹ * g ∈ H := (QuotientGroup.eq_one_iff _).mp <| by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hm, inv_mul_cancel]
  rw [show g * x * g⁻¹ = t ^ m * (((t ^ m)⁻¹ * g) * x * ((t ^ m)⁻¹ * g)⁻¹) * (t ^ m)⁻¹ by group]
  exact hconjZpow m _ (hconjH hh₀ x hx)

private lemma commutator_le_preimageRangeSubgroup {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    (t : G) (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    commutator G ≤ preimageRangeSubgroup H t := by
  let L := preimageRangeSubgroup H t
  have _ : L.Normal := normal_preimageRangeSubgroup H t hgen
  let q := QuotientGroup.mk' L
  have hcomm_H : ∀ {a b : G}, a ∈ H → b ∈ H → Commute (q a) (q b) := by
    intro a b ha hb
    apply QuotientGroup.commute_mk_iff.mpr
    refine (mem_preimageRangeSubgroup H t _).mpr ⟨H.mul_mem (H.mul_mem (H.mul_mem ha hb)
      (H.inv_mem ha)) (H.inv_mem hb), 0, ?_⟩
    have h1 : Group.Abelianization.of ⁅(⟨a, ha⟩ : H), (⟨b, hb⟩ : H)⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    have hcoe : (⟨⁅a, b⁆, H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha))
        (H.inv_mem hb)⟩ : H) = ⁅(⟨a, ha⟩ : H), (⟨b, hb⟩ : H)⁆ :=
      Subtype.ext (by simp [commutatorElement_def])
    rw [map_zero, hcoe, h1, ofMul_one]
  have hcomm_t : ∀ {a : G}, a ∈ H → Commute (q t) (q a) := by
    intro a ha
    have hmem : t⁻¹ * a * t * a⁻¹ ∈ L := by
      refine (mem_preimageRangeSubgroup H t _).mpr ⟨H.mul_mem (‹H.Normal›.conj_mem' a ha t)
        (H.inv_mem ha), Additive.ofMul (Group.Abelianization.of ⟨a, ha⟩), ?_⟩
      rw [abConjSubIdEnd_of]; congr 2; apply Subtype.ext; simp
    have hq1 : q (t⁻¹ * a * t * a⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at hq1
    exact Commute.symm (by
      calc q a * q t = q t * ((q t)⁻¹ * q a * q t) := by group
        _ = q t * q a := by rw [hq1])
  have _ : IsMulCommutative (G ⧸ L) := ⟨⟨fun u v ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective v
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (a : G ⧸ H))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgen ▸ Subgroup.mem_top (b : G ⧸ H))
    have haH : (t ^ m)⁻¹ * a ∈ H := (QuotientGroup.eq_one_iff _).mp <| by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hm, inv_mul_cancel]
    have hbH : (t ^ n)⁻¹ * b ∈ H := (QuotientGroup.eq_one_iff _).mp <| by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hn, inv_mul_cancel]
    let ha' := (t ^ m)⁻¹ * a; let hb' := (t ^ n)⁻¹ * b
    have hqa : q a = q t ^ m * q ha' := by
      rw [show a = t ^ m * ha' by dsimp [ha']; group, map_mul, map_zpow]
    have hqb : q b = q t ^ n * q hb' := by
      rw [show b = t ^ n * hb' by dsimp [hb']; group, map_mul, map_zpow]
    change q a * q b = q b * q a
    rw [hqa, hqb]
    exact (((Commute.refl (q t)).zpow_left m).zpow_right n |>.mul_right
      ((hcomm_t hbH).zpow_left m)).mul_left (((hcomm_t haH).symm.zpow_right n).mul_right
        (hcomm_H haH hbH)) |>.eq⟩⟩
  have hker := Group.Abelianization.commutator_le_ker q
  rwa [QuotientGroup.ker_mk'] at hker

/-- Commutator identification in any universe: for $H \trianglelefteq G$ with
$G / H = \langle t H \rangle$, $[G, G]$ equals the preimage in $H$ of $(\tau - 1)(H^{\mathrm{ab}})$.
-/
theorem commutator_eq_preimage_range_abConjSubId {G : Type u} [Group G] (H : Subgroup G)
    [H.Normal] (t : G) (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    commutator G =
      ((LinearMap.range (abConjSubIdEnd H t)).toAddSubgroup.toSubgroup.comap
        (Group.Abelianization.of : H →* Group.Abelianization H)).map H.subtype :=
  le_antisymm (commutator_le_preimageRangeSubgroup H t hgen)
    (preimageRangeSubgroup_le_commutator H t)

/-- Commutator identification for `G : Type` in terms of `tauSubIdLinEnd`. -/
theorem commutator_eq_preimage_range_tauSubId {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    (t : G) (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    commutator G =
      ((LinearMap.range (tauSubIdLinEnd H t)).toAddSubgroup.toSubgroup.comap
        (Group.Abelianization.of : H →* Group.Abelianization H)).map H.subtype := by
  rw [← abConjSubIdEnd_eq_tauSubIdLinEnd]
  exact commutator_eq_preimage_range_abConjSubId H t hgen

/-- Abelianization counting formula in any universe `Type u`:
$|G / G'| = |G / H| \cdot |A^\tau|$. -/
theorem prop_countp {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    Nat.card (Group.Abelianization G) =
      Nat.card (G ⧸ H) * Nat.card ↥(LinearMap.ker (abConjSubIdEnd H t)) := by
  let f := abConjSubIdEnd H t
  let K : Subgroup H :=
    (LinearMap.range f).toAddSubgroup.toSubgroup.comap
      (Group.Abelianization.of : H →* Group.Abelianization H)
  have hcomm_eq : commutator G = K.map H.subtype :=
    commutator_eq_preimage_range_abConjSubId H t hgen
  have hcomm_le : commutator G ≤ H := by
    rw [hcomm_eq]; rintro _ ⟨h, -, rfl⟩; exact h.2
  have hmul : (commutator G).relIndex H * H.index = (commutator G).index :=
    Subgroup.relIndex_mul_index hcomm_le
  have hrel : (commutator G).relIndex H = K.index := by
    rw [Subgroup.relIndex, hcomm_eq, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  let φ : H →* Multiplicative (Additive (Group.Abelianization H) ⧸ LinearMap.range f) :=
    { toFun := fun h ↦ Multiplicative.ofAdd (Submodule.Quotient.mk (Additive.ofMul
        (Group.Abelianization.of h)))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [map_mul, ofMul_mul, ofAdd_add] }
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, rfl⟩ := Additive.ofMul.surjective y
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨h, rfl⟩
  have hφ_ker : φ.ker = K := by
    ext h
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd
      (Submodule.Quotient.mk (Additive.ofMul (Group.Abelianization.of h))) = 1 ↔ _
    rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
    rfl
  have _ : K.Normal := hφ_ker ▸ φ.normal_ker
  have hquot_equiv :
      (H ⧸ K) ≃* Multiplicative (Additive (Group.Abelianization H) ⧸ LinearMap.range f) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have hK_card : K.index = Nat.card (Additive (Group.Abelianization H) ⧸ LinearMap.range f) := by
    rw [Subgroup.index_eq_card, Nat.card_congr hquot_equiv.toEquiv,
      Nat.card_congr Multiplicative.toAdd]
  have _ : Finite (Additive (Group.Abelianization H)) :=
    (Equiv.finite_iff Additive.toMul).mpr (Quotient.finite _)
  have _ : Finite ↥(LinearMap.range f) := Subtype.finite
  have hcard1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have hcard2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
  rw [Nat.card_congr f.quotKerEquivRange.toEquiv, mul_comm] at hcard1
  have hker_quot : Nat.card (Additive (Group.Abelianization H) ⧸ LinearMap.range f) =
      Nat.card ↥(LinearMap.ker f) :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hcard2.symm.trans hcard1)
  change Nat.card (G ⧸ commutator G) = _
  rw [← Subgroup.index_eq_card (H := commutator G), ← hmul, mul_comm, hrel, hK_card,
    hker_quot, Subgroup.index_eq_card]

/-- Abelianization counting formula for `G : Type` in terms of `tauSubIdLinEnd`. -/
theorem prop_countp_type {G : Type} [Group G] [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    Nat.card (Group.Abelianization G) =
      Nat.card (G ⧸ H) * Nat.card ↥(LinearMap.ker (tauSubIdLinEnd H t)) := by
  rw [← abConjSubIdEnd_eq_tauSubIdLinEnd]
  exact prop_countp H t hgen

end CountP

/-! ## 3. Main Theorem and Universe Transport -/

section TheoremThmP

/-- Exact-sequence formulation for a finite group $G$ and normal subgroup $H$ with
$G/H = \langle t H \rangle$:
$0 \to \ker(\mathrm{Ver}) \to G^{\mathrm{ab}} \to A^\tau \to \mathrm{coker}(M(H) \to M(G)) \to 0$
is exact. -/
theorem theorem_thmp_exact_sequence {G : Type} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    (t : G) (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    LinearMap.ker (verToTauFixed H t hgen) = LinearMap.ker (verLinHom H) ∧
      LinearMap.range (verToTauFixed H t hgen) = LinearMap.ker (tauFixedToCokerSchur H t) ∧
      Function.Surjective (tauFixedToCokerSchur H t) ∧
      Nonempty ((LinearMap.ker (tauSubIdLinEnd H t) ⧸
          LinearMap.range (verToTauFixed H t hgen)) ≃+
        (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype))) :=
  ⟨ker_verToTauFixed_eq_ker_verLinHom H t hgen,
    range_verToTauFixed_eq_ker_tauFixedToCokerSchur H t hgen,
    tauFixedToCokerSchur_surjective H t hgen,
    ⟨tauFixedQuotVerAddEquivCokerSchur H t hgen⟩⟩

private lemma natCard_ker_verLinHom_eq_verHom {G : Type} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card ↥(LinearMap.ker (verLinHom H)) = Nat.card ↥(verHom H).ker := by
  have hrel (x : Additive (Group.Abelianization G)) :
      verLinHom H x = Additive.ofMul (verHom H (Additive.toMul x)) := by
    obtain ⟨y, rfl⟩ := Additive.ofMul.surjective x
    obtain ⟨g, rfl⟩ := abelianization_of_surjective G y
    rw [verLinHom_of, toMul_ofMul, verHom_of]
  refine Nat.card_congr
    ⟨fun x ↦ ⟨Additive.toMul x.1, MonoidHom.mem_ker.mpr <| Additive.ofMul.injective <| by
        rw [← hrel x.1, LinearMap.mem_ker.mp x.2]; rfl⟩,
      fun y ↦ ⟨Additive.ofMul y.1, LinearMap.mem_ker.mpr <| by
        rw [hrel, toMul_ofMul, MonoidHom.mem_ker.mp y.2]; rfl⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩

/-- Transfer kernel formula for `G : Type`:
$|\ker(\mathrm{Ver}_H)| = |G / H| \cdot |\mathrm{coker}(M(H) \to M(G))|$. -/
theorem theorem_thmp_type {G : Type} [Group G] [Finite G] (H : Subgroup G) [H.Normal] (t : G)
    (hgen : Subgroup.zpowers (t : G ⧸ H) = ⊤) :
    Nat.card ↥(verHom H).ker = Nat.card (G ⧸ H) * Nat.card (Group.SchurMultiplier G ⧸
        LinearMap.range (Group.SchurMultiplier.map H.subtype)) := by
  let f := verToTauFixed H t hgen
  have _ : Finite (Additive (Group.Abelianization G)) :=
    (Equiv.finite_iff Additive.toMul).mpr (Quotient.finite _)
  have _ : Finite (Additive (Group.Abelianization H)) :=
    (Equiv.finite_iff Additive.toMul).mpr (Quotient.finite _)
  have _ : Finite ↥(LinearMap.ker (tauSubIdLinEnd H t)) := Subtype.finite
  have _ : Finite ↥(LinearMap.range f) := Subtype.finite
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  rw [Nat.card_congr f.quotKerEquivRange.toEquiv, ker_verToTauFixed_eq_ker_verLinHom H t hgen,
    natCard_ker_verLinHom_eq_verHom H, Nat.card_congr Additive.toMul, mul_comm] at h1
  have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
  rw [Nat.card_congr (tauFixedQuotVerAddEquivCokerSchur H t hgen).toEquiv] at h2
  have h3 := prop_countp_type H t hgen
  rw [h2] at h3
  have heq : Nat.card (LinearMap.range f) * Nat.card ↥(verHom H).ker =
      Nat.card (LinearMap.range f) * (Nat.card (G ⧸ H) * Nat.card
        (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype))) := by
    rw [← h1, h3]; ring
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos heq

/-- Invariance of $|\ker(\mathrm{Ver}_H)|$ under a group isomorphism $e : G \simeq^* G'$ across
arbitrary universes. -/
theorem natCard_ker_verHom_congr {G : Type u} {G' : Type v} [Group G] [Group G']
    (H : Subgroup G) [H.FiniteIndex] (e : G ≃* G') [(H.map e.toMonoidHom).FiniteIndex] :
    Nat.card ↥(verHom H).ker = Nat.card ↥(verHom (H.map e.toMonoidHom)).ker := by
  let H' := H.map e.toMonoidHom
  let eH : H ≃* H' := e.subgroupMap H
  let eAb := e.abelianizationCongr
  let eAbH := eH.abelianizationCongr
  have hcomm (x : Group.Abelianization G) : verHom H' (eAb x) = eAbH (verHom H x) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change verHom H' (Group.Abelianization.of (e g)) = eAbH (verHom H (Group.Abelianization.of g))
    rw [verHom_of, verHom_of, MonoidHom.transfer_apply_of_mulEquiv e
      (rfl : H.map e.toMonoidHom = H') (Group.Abelianization.of : H' →* Group.Abelianization H')
      (ϕ := eAbH.toMonoidHom.comp (Group.Abelianization.of : H →* Group.Abelianization H))
      (fun _ ↦ rfl) g, MonoidHom.transfer_comp]; rfl
  refine Nat.card_congr
    ⟨fun x ↦ ⟨eAb x.1, MonoidHom.mem_ker.mpr <| by
        rw [hcomm, MonoidHom.mem_ker.mp x.2, map_one]⟩,
      fun y ↦ ⟨eAb.symm y.1, MonoidHom.mem_ker.mpr <| eAbH.injective <| by
        rw [← hcomm, eAb.apply_symm_apply, MonoidHom.mem_ker.mp y.2, map_one]⟩,
      fun x ↦ Subtype.ext (eAb.symm_apply_apply x.1),
      fun y ↦ Subtype.ext (eAb.apply_symm_apply y.1)⟩

/-- Additive isomorphism $\mathrm{coker}(M(H) \to M(G)) \simeq+ \mathrm{coker}(M(H') \to M(G'))$
induced by a group isomorphism $e : G \simeq^* G'$ across arbitrary universes. -/
noncomputable def cokerSchurMultiplier_congr {G : Type u} {G' : Type v} [Group G] [Group G']
    (H : Subgroup G) (e : G ≃* G') :
    (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype)) ≃+
      (Group.SchurMultiplier G' ⧸
        LinearMap.range (Group.SchurMultiplier.map (H.map e.toMonoidHom).subtype)) := by
  let H' := H.map e.toMonoidHom
  let eH : H ≃* H' := e.subgroupMap H
  let S := LinearMap.range (Group.SchurMultiplier.map H.subtype)
  let S' := LinearMap.range (Group.SchurMultiplier.map H'.subtype)
  have h1 : S ≤ S'.comap (Group.SchurMultiplier.congr e).toLinearMap := by
    rintro _ ⟨z, rfl⟩
    refine ⟨Group.SchurMultiplier.map eH.toMonoidHom z, ?_⟩
    change Group.SchurMultiplier.map H'.subtype (Group.SchurMultiplier.map eH.toMonoidHom z) =
      Group.SchurMultiplier.congr e (Group.SchurMultiplier.map H.subtype z)
    rw [Group.SchurMultiplier.congr_apply, Group.SchurMultiplier.map_comp_apply,
      Group.SchurMultiplier.map_comp_apply]
    congr 1
  have h2 : S' ≤ S.comap (Group.SchurMultiplier.congr e.symm).toLinearMap := by
    rintro _ ⟨z, rfl⟩
    refine ⟨Group.SchurMultiplier.map eH.symm.toMonoidHom z, ?_⟩
    change Group.SchurMultiplier.map H.subtype (Group.SchurMultiplier.map eH.symm.toMonoidHom z) =
      Group.SchurMultiplier.congr e.symm (Group.SchurMultiplier.map H'.subtype z)
    rw [Group.SchurMultiplier.congr_apply, Group.SchurMultiplier.map_comp_apply,
      Group.SchurMultiplier.map_comp_apply]
    congr 1
  refine (LinearEquiv.ofLinearMap
    (Submodule.mapQ S S' (Group.SchurMultiplier.congr e).toLinearMap h1)
    (Submodule.mapQ S' S (Group.SchurMultiplier.congr e.symm).toLinearMap h2)
    (LinearMap.ext fun q ↦ ?_) (LinearMap.ext fun q ↦ ?_)).toAddEquiv
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S' q
    change Submodule.mapQ S S' _ h1 (Submodule.mapQ S' S _ h2 (Submodule.Quotient.mk x)) = _
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
    simp [Group.SchurMultiplier.congr_apply, Group.SchurMultiplier.map_comp_apply]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    change Submodule.mapQ S' S _ h2 (Submodule.mapQ S S' _ h1 (Submodule.Quotient.mk x)) = _
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
    simp [Group.SchurMultiplier.congr_apply, Group.SchurMultiplier.map_comp_apply]

/-- Transfer kernel formula in any universe `Type u`: for any finite group $G$ and normal
subgroup $H \trianglelefteq G$ with $G/H$ cyclic,
$$|\ker(\mathrm{Ver}_H)| = |G / H| \cdot |\mathrm{coker}(M(H) \to M(G))|.$$ -/
theorem theorem_thmp {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    [IsCyclic (G ⧸ H)] :
    Nat.card ↥(verHom H).ker = Nat.card (G ⧸ H) * Nat.card (Group.SchurMultiplier G ⧸
        LinearMap.range (Group.SchurMultiplier.map H.subtype)) := by
  obtain ⟨G₀, _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
  let H₀ : Subgroup G₀ := H.map e.toMonoidHom
  have _ : H₀.Normal := Subgroup.Normal.map ‹H.Normal› e.toMonoidHom e.surjective
  let qEquiv : (G ⧸ H) ≃* (G₀ ⧸ H₀) := QuotientGroup.congr H H₀ e rfl
  have _ : IsCyclic (G₀ ⧸ H₀) := isCyclic_of_surjective qEquiv.toMonoidHom qEquiv.surjective
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (G₀ ⧸ H₀))
  obtain ⟨t₀, rfl⟩ := QuotientGroup.mk_surjective q
  have hmain := theorem_thmp_type H₀ t₀ hq
  rw [← natCard_ker_verHom_congr H e, ← Nat.card_congr qEquiv.toEquiv,
    ← Nat.card_congr (cokerSchurMultiplier_congr H e).toEquiv] at hmain
  exact hmain

end TheoremThmP

/-! ## 4. Corollaries and $p$-Group Bounds -/

section CorollariesAndBounds

private lemma finite_schurMultiplier_coker {G : Type u} [Group G] [Finite G] (H : Subgroup G) :
    Finite (Group.SchurMultiplier G ⧸ LinearMap.range (Group.SchurMultiplier.map H.subtype)) :=
  have _ := (schurMultiplier_finite_and_annihilated G).1
  Quotient.finite _

/-- Divisibility and lower bound for the transfer kernel: $p \mid |\ker \mathrm{Ver}|$ and
$p \le |\ker \mathrm{Ver}|$ when $G/H$ is cyclic of order $p$. -/
theorem corollary_main_a {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    [IsCyclic (G ⧸ H)] {p : ℕ} (hp : Nat.card (G ⧸ H) = p) :
    p ∣ Nat.card ↥(verHom H).ker ∧ p ≤ Nat.card ↥(verHom H).ker := by
  have _ := finite_schurMultiplier_coker H
  have hcard := theorem_thmp H
  rw [hp] at hcard
  rw [hcard]
  exact ⟨dvd_mul_right p _, Nat.le_mul_of_pos_right p Nat.card_pos⟩

/-- Upper bound for the transfer kernel in cyclic quotients:
$|\ker \mathrm{Ver}| \le p \cdot |M(G)|$ when $G/H$ is cyclic of order $p$. -/
theorem corollary_main_b {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    [IsCyclic (G ⧸ H)] {p : ℕ} (hp : Nat.card (G ⧸ H) = p) :
    Nat.card ↥(verHom H).ker ≤ p * Nat.card (Group.SchurMultiplier G) := by
  have _ := (schurMultiplier_finite_and_annihilated G).1
  have hcard := theorem_thmp H
  rw [hp] at hcard
  have hq := Submodule.card_eq_card_quotient_mul_card
    (LinearMap.range (Group.SchurMultiplier.map H.subtype))
  have hle : Nat.card (Group.SchurMultiplier G ⧸
      LinearMap.range (Group.SchurMultiplier.map H.subtype)) ≤ Nat.card (Group.SchurMultiplier G) :=
    hq ▸ Nat.le_mul_of_pos_left _ Nat.card_pos
  rw [hcard]
  exact Nat.mul_le_mul_left p hle

/-- Exact minimality criterion for the transfer kernel: $|\ker \mathrm{Ver}| = p$ iff
$M(H) \to M(G)$ is surjective. -/
theorem corollary_main_c {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    [IsCyclic (G ⧸ H)] {p : ℕ} (hp : Nat.card (G ⧸ H) = p) :
    Nat.card ↥(verHom H).ker = p ↔ Function.Surjective (Group.SchurMultiplier.map H.subtype) := by
  have _ := finite_schurMultiplier_coker H
  have hcard := theorem_thmp H
  have hp_pos : 0 < p := hp ▸ Nat.card_pos
  rw [hp] at hcard
  have hsub : Subsingleton (Group.SchurMultiplier G ⧸
      LinearMap.range (Group.SchurMultiplier.map H.subtype)) ↔
      Nat.card (Group.SchurMultiplier G ⧸
        LinearMap.range (Group.SchurMultiplier.map H.subtype)) = 1 :=
    (Nat.card_eq_one_iff_unique.trans (and_iff_left inferInstance)).symm
  rw [hcard, ← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff, hsub]
  exact ⟨fun h ↦ Nat.mul_left_cancel hp_pos (h.trans (mul_one p).symm), fun h ↦ by rw [h, mul_one]⟩

/-- Trivial-multiplier case: if $M(G)$ is trivial and $G/H$ is cyclic of order $p$, then
$|\ker \mathrm{Ver}| = p$. -/
theorem corollary_main_c_trivial {G : Type u} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    [IsCyclic (G ⧸ H)] {p : ℕ} (hp : Nat.card (G ⧸ H) = p)
    (hM : Subsingleton (Group.SchurMultiplier G)) :
    Nat.card ↥(verHom H).ker = p :=
  (corollary_main_c H hp).mpr fun y ↦ ⟨0, Subsingleton.elim _ y⟩

/-- In a finite $p$-group $G$ ($p$ prime), any subgroup $H \le G$ of index $p$ is normal. -/
theorem normal_of_isPGroup_of_index_eq_prime {G : Type u} [Group G] [Finite G] {p : ℕ}
    (hp : Nat.Prime p) (hG : IsPGroup p G) (H : Subgroup G) (hH : H.index = p) : H.Normal := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  have hdvd : p ∣ p ^ k := by
    calc p = H.index := hH.symm
      _ ∣ Nat.card G := H.index_dvd_card
      _ = p ^ k := hk
  have hk0 : k ≠ 0 := fun h ↦ by rw [h, pow_zero] at hdvd; exact hp.not_dvd_one hdvd
  have hmin : (Nat.card G).minFac = p := by rw [hk, hp.pow_minFac hk0]
  exact Subgroup.normal_of_index_eq_minFac_card (hH.trans hmin.symm)

/-- Specialization to finite $p$-groups: for a subgroup $H \le G$ of prime index $p$,
$|\ker \mathrm{Ver}| = p \cdot |\mathrm{coker}(M(H) \to M(G))| \le p \cdot |M(G)|$, with equality
iff $M(H) \to M(G)$ is the zero map. -/
theorem theorem_thmp_pgroup {G : Type u} [Group G] [Finite G] {p : ℕ} (hp : Nat.Prime p)
    (hG : IsPGroup p G) (H : Subgroup G) (hH : H.index = p) :
    Nat.card ↥(verHom H).ker = p * Nat.card (Group.SchurMultiplier G ⧸
        LinearMap.range (Group.SchurMultiplier.map H.subtype)) ∧
      Nat.card ↥(verHom H).ker ≤ p * Nat.card (Group.SchurMultiplier G) ∧
      (Nat.card ↥(verHom H).ker = p * Nat.card (Group.SchurMultiplier G) ↔
        Group.SchurMultiplier.map H.subtype = 0) := by
  have _ : H.Normal := normal_of_isPGroup_of_index_eq_prime hp hG H hH
  have _ : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (G ⧸ H) = p := by rw [← Subgroup.index_eq_card, hH]
  have _ : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hcard
  have heq : Nat.card ↥(verHom H).ker = p * Nat.card (Group.SchurMultiplier G ⧸
      LinearMap.range (Group.SchurMultiplier.map H.subtype)) := hcard ▸ theorem_thmp H
  have hle : Nat.card ↥(verHom H).ker ≤ p * Nat.card (Group.SchurMultiplier G) :=
    corollary_main_b H hcard
  have _ := (schurMultiplier_finite_and_annihilated G).1
  have _ := finite_schurMultiplier_coker H
  have hmul := Submodule.card_eq_card_quotient_mul_card
    (LinearMap.range (Group.SchurMultiplier.map H.subtype))
  rw [mul_comm] at hmul
  have hiff : Nat.card ↥(verHom H).ker = p * Nat.card (Group.SchurMultiplier G) ↔
      Group.SchurMultiplier.map H.subtype = 0 := by
    have hsub : Subsingleton ↥(LinearMap.range (Group.SchurMultiplier.map H.subtype)) ↔
        Nat.card ↥(LinearMap.range (Group.SchurMultiplier.map H.subtype)) = 1 :=
      (Nat.card_eq_one_iff_unique.trans (and_iff_left inferInstance)).symm
    have hpos : 0 < p * Nat.card (Group.SchurMultiplier G ⧸
        LinearMap.range (Group.SchurMultiplier.map H.subtype)) :=
      Nat.mul_pos hp.pos Nat.card_pos
    rw [heq, hmul, ← mul_assoc, ← LinearMap.range_eq_bot, ← Submodule.subsingleton_iff_eq_bot, hsub]
    exact ⟨fun h ↦ (Nat.mul_left_cancel hpos ((mul_one _).trans h)).symm,
      fun h ↦ by rw [h, mul_one]⟩
  exact ⟨heq, hle, hiff⟩

/-- Transfer kernel bound for finite $p$-groups: for every finite $p$-group $G$ and every
subgroup $H \le G$ of index $p$, $|\ker \mathrm{Ver}| \le p \cdot |M(G)|$. -/
theorem theorem_TM {G : Type u} [Group G] [Finite G] {p : ℕ} (hp : Nat.Prime p)
    (hG : IsPGroup p G) (H : Subgroup G) (hH : H.index = p) :
    Nat.card ↥(verHom H).ker ≤ p * Nat.card (Group.SchurMultiplier G) :=
  (theorem_thmp_pgroup hp hG H hH).2.1

/-- Transfer kernel bound for finite $2$-groups: for every finite $2$-group $G$ and every
subgroup $H \le G$ of index $2$, $|\ker \mathrm{Ver}| \le 2 \cdot |M(G)|$. -/
theorem conjecture_Con2 {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (H : Subgroup G) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker ≤ 2 * Nat.card (Group.SchurMultiplier G) :=
  theorem_TM Nat.prime_two hG H hH

/-- Trivial-multiplier transfer kernel order for finite $2$-groups: for every finite $2$-group
$G$ with trivial Schur multiplier and every subgroup $H \le G$ of index $2$,
$|\ker \mathrm{Ver}| = 2$. -/
theorem group_conjecture_1 {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hM : Subsingleton (Group.SchurMultiplier G)) (H : Subgroup G) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker = 2 := by
  have _ : H.Normal := normal_of_isPGroup_of_index_eq_prime Nat.prime_two hG H hH
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (G ⧸ H) = 2 := by rw [← Subgroup.index_eq_card, hH]
  have _ : IsCyclic (G ⧸ H) := isCyclic_of_prime_card hcard
  exact corollary_main_c_trivial H hcard hM

end CorollariesAndBounds

end Papers.arxiv_2610_38640
