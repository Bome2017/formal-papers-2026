module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee and Abisek Dewan,
   "An Eventown Result for Multisets", arXiv:2610.21636 (v1),
   https://arxiv.org/abs/2610.21636. Original paper copyright (c) 2026 Anirban Banerjee and
   Abisek Dewan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.InformationSet

import TauCeti.InformationTheory.Coding.Binary.Generators
import TauCeti.InformationTheory.Coding.Duality

/-!
# Linear-Algebraic Foundations, Binary Hamming Isometries, and Classical Set Eventown Theory

This module develops the linear-algebraic and coding-theoretic foundations for Anirban Banerjee
and Abisek Dewan, *An Eventown Result for Multisets* (`arXiv:2610.21636v1`), together with the
classical Berlekamp–Graver Eventown bound, its self-orthogonal binary code characterization, and
non-paired extremal witnesses.

## Main declarations

* **Disjoint information sets of self-orthogonal codes**:
  * `exists_disjoint_isInformationSet`: every self-orthogonal linear code `C : Submodule F (ι → F)`
    over a field `F` on a finite coordinate type `ι` admits two disjoint information sets
    `I, K : Set ι`, each of cardinality `Module.finrank F C`.
  * `exists_disjoint_finset_isInformationSet`: `Finset` version of the disjoint information-set
    decomposition.
  * `exists_disjoint_card_eq_injective_restrict`: binary `Fin n` specialization providing disjoint
    `I, K : Finset (Fin n)` of cardinality `d` with injective coordinate restrictions on `C`.
* **Binary linear Hamming-weight isometries**:
  * `exists_equiv_of_hammingNorm_eq`, `exists_equiv_symm_of_hammingNorm_eq`: every
    Hamming-weight-preserving `ZMod 2`-linear equivalence `(α → ZMod 2) ≃ₗ[ZMod 2] (β → ZMod 2)`
    between finite coordinate spaces is induced by a coordinate equivalence `τ : α ≃ β`.
  * `exists_equiv_of_hammingNorm_add_eq`: affine-shifted binary weight identity
    `∀ u, hammingNorm (u + a) = hammingNorm (T u + b)` forces `T a = b` and yields a coordinate
    equivalence `τ : α ≃ β` transporting `a` to `b` and `T` to coordinate relabelling.
* **Classical Eventown families and `m = 1` extremal characterization**:
  * `IsSetEventown`, `isSetEventown_def`, `isSetEventown_iff`,
    `isSetEventown_iff_even_card_and_pairwise`: Eventown set families and equivalence between
    all-pairs intersection evenness and member evenness plus distinct-pair evenness.
  * `charVecZMod2`, `charVecZMod2Equiv`, `hammingNorm_charVecZMod2`, `charVecZMod2_dotProduct`:
    `ZMod 2`-valued characteristic vectors of finite sets, bijection with `α → ZMod 2`, Hamming
    weight, and modulo-`2` intersection dot product.
  * `IsSetEventown.card_le_two_pow_div_two`: Berlekamp–Graver classical Eventown bound
    `#𝒜 ≤ 2 ^ (Fintype.card α / 2)`.
  * `pairedEventownFamily`, `isSetEventown_pairedEventownFamily`, `card_pairedEventownFamily`:
    standard paired-unions attainment family on `Fin n` of cardinality `2 ^ (n / 2)`.
  * `isSetEventown_and_card_eq_iff_exists_isSelfOrthogonal`: classical extremal Eventown families
    of size `2 ^ (Fintype.card α / 2)` correspond precisely to self-orthogonal subspaces of
    `α → ZMod 2` of dimension `Fintype.card α / 2`.
  * `exists_isSetEventown_card_eq_not_paired_fin_seven`: the `[7, 3, 4]_2` simplex code yields an
    extremal Eventown family of size `8` on `Fin 7` whose nonempty members all have cardinality
    `4`, and which is not permutation-equivalent to `pairedEventownFamily 7`.

## Source correspondence

From `main.tex` (`arXiv:2610.21636v1`):

* Section 1 (`main.tex` lines 127–132): `IsSetEventown`,
  `isSetEventown_iff_even_card_and_pairwise`, `IsSetEventown.card_le_two_pow_div_two`,
  `pairedEventownFamily`, `isSetEventown_pairedEventownFamily`, `card_pairedEventownFamily`.
* Section 1.2 (`main.tex` lines 186–187, 198–199): `charVecZMod2`, `charVecZMod2Equiv`,
  `isSetEventown_and_card_eq_iff_exists_isSelfOrthogonal`,
  `exists_isSetEventown_card_eq_not_paired_fin_seven`.
* Section 2, Lemma 2.1 (`main.tex` lines 209–237): `exists_disjoint_isInformationSet`,
  `exists_disjoint_finset_isInformationSet`, `exists_disjoint_card_eq_injective_restrict`.
* Section 2, Lemma 2.3 proof (`main.tex` lines 395–402): `exists_equiv_of_hammingNorm_eq`,
  `exists_equiv_symm_of_hammingNorm_eq`, `exists_equiv_of_hammingNorm_add_eq`.
-/

public section

namespace Papers.arxiv_2610_21636

open Finset Matrix

/-! ### Disjoint information sets of self-orthogonal linear codes -/

section Field

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Every self-orthogonal linear code `C` over a field `F` on a finite coordinate type `ι` admits
two disjoint information sets `I, K : Set ι`, each of cardinality `Module.finrank F C`. -/
theorem exists_disjoint_isInformationSet {C : Submodule F (ι → F)}
    (hC : C.IsSelfOrthogonal) :
    ∃ I K : Set ι, Disjoint I K ∧
      I.ncard = Module.finrank F C ∧
      K.ncard = Module.finrank F C ∧
      TauCeti.IsInformationSet C I ∧
      TauCeti.IsInformationSet C K := by
  classical
  obtain ⟨I, _, hI⟩ := TauCeti.exists_isInformationSet C
  have hI_card : I.ncard = Module.finrank F C := hI.ncard_eq_finrank
  have hshI : TauCeti.shorten C I = ⊥ := by
    apply le_bot_iff.mp
    calc
      TauCeti.shorten C I ≤ TauCeti.shorten C.euclideanDual I :=
        TauCeti.shorten_mono hC.le_euclideanDual I
      _ = (TauCeti.puncture C I).euclideanDual := (TauCeti.euclideanDual_puncture I C).symm
      _ = ⊥ := by rw [hI.puncture_eq_top, Submodule.euclideanDual_top_eq_bot]
  have hdim_compl : Module.finrank F (TauCeti.puncture C Iᶜ) = Module.finrank F C := by
    have hrn := TauCeti.finrank_shorten_add_finrank_puncture_compl C I
    rw [hshI, finrank_bot, zero_add] at hrn
    exact hrn
  obtain ⟨K', _, hK'⟩ := TauCeti.exists_isInformationSet (TauCeti.puncture C Iᶜ)
  let K : Set ι := Subtype.val '' K'
  have hdisj : Disjoint I K := by
    refine Set.disjoint_left.mpr fun x hxI hxK ↦ ?_
    obtain ⟨⟨y, hyIc⟩, _, rfl⟩ := hxK
    exact hyIc hxI
  have hK_card : K.ncard = Module.finrank F C := by
    rw [Set.ncard_image_of_injective K' Subtype.val_injective, hK'.ncard_eq_finrank, hdim_compl]
  have hres_bij : Function.Bijective
      (fun c : C ↦ (⟨fun j : ↥(Iᶜ) ↦ (c : ι → F) j,
        TauCeti.mem_puncture.mpr ⟨c.1, c.2, fun _ ↦ rfl⟩⟩ : TauCeti.puncture C Iᶜ)) := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun y ↦ ?_⟩
    · have hval : ∀ j : ↥(Iᶜ), (c₁ : ι → F) j = (c₂ : ι → F) j :=
        fun j ↦ congrFun (congrArg Subtype.val h) j
      have hmem : (fun i : I ↦ (c₁ : ι → F) i - (c₂ : ι → F) i) ∈ TauCeti.shorten C I := by
        refine TauCeti.mem_shorten.mpr
          ⟨(c₁ : ι → F) - (c₂ : ι → F), C.sub_mem c₁.2 c₂.2, fun i hi ↦ ?_, fun _ ↦ rfl⟩
        exact sub_eq_zero.mpr (hval ⟨i, hi⟩)
      rw [hshI, Submodule.mem_bot] at hmem
      ext i
      by_cases hi : i ∈ I
      · exact sub_eq_zero.mp (congrFun hmem ⟨i, hi⟩)
      · exact hval ⟨i, hi⟩
    · obtain ⟨x, hxC, hxy⟩ := TauCeti.mem_puncture.mp y.2
      exact ⟨⟨x, hxC⟩, Subtype.ext (funext hxy)⟩
  let eK : K' ≃ K := Equiv.Set.image Subtype.val K' Subtype.val_injective
  have hK_info : TauCeti.IsInformationSet C K := by
    rw [TauCeti.isInformationSet_def]
    have hcomp : (fun c : C ↦ fun k : K ↦ (c : ι → F) k) =
        (Equiv.arrowCongr eK (Equiv.refl F)) ∘
          (fun y : TauCeti.puncture C Iᶜ ↦ fun k' : K' ↦ (y : ↥(Iᶜ) → F) k') ∘
          (fun c : C ↦ (⟨fun j : ↥(Iᶜ) ↦ (c : ι → F) j,
            TauCeti.mem_puncture.mpr ⟨c.1, c.2, fun _ ↦ rfl⟩⟩ : TauCeti.puncture C Iᶜ)) := by
      ext c k
      simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply]
      have hk : (((eK.symm k : K') : ↥(Iᶜ)) : ι) = (eK (eK.symm k) : ι) := rfl
      rw [hk, eK.apply_symm_apply]
    rw [hcomp]
    exact (Equiv.arrowCongr eK (Equiv.refl F)).bijective.comp (hK'.bijective.comp hres_bij)
  exact ⟨I, K, hdisj, hI_card, hK_card, hI, hK_info⟩

/-- Every self-orthogonal linear code `C` over a field `F` on a finite coordinate type `ι` admits
two disjoint finite sets `I, K : Finset ι`, each of cardinality `Module.finrank F C`, whose
underlying coordinate sets are information sets of `C`. -/
theorem exists_disjoint_finset_isInformationSet {C : Submodule F (ι → F)}
    (hC : C.IsSelfOrthogonal) :
    ∃ I K : Finset ι, Disjoint I K ∧
      #I = Module.finrank F C ∧
      #K = Module.finrank F C ∧
      TauCeti.IsInformationSet C (I : Set ι) ∧
      TauCeti.IsInformationSet C (K : Set ι) := by
  classical
  obtain ⟨I₀, K₀, hdisj, hI_card, hK_card, hI, hK⟩ := exists_disjoint_isInformationSet hC
  refine ⟨I₀.toFinset, K₀.toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
  · rw [← Set.ncard_coe_finset, Set.coe_toFinset, hI_card]
  · rw [← Set.ncard_coe_finset, Set.coe_toFinset, hK_card]
  · rwa [Set.coe_toFinset]
  · rwa [Set.coe_toFinset]

end Field

/-- For any self-orthogonal binary subspace `C : Submodule (ZMod 2) (Fin n → ZMod 2)` of dimension
`d`, there exist disjoint coordinate subsets `I, K : Finset (Fin n)` of cardinality `d` such that
coordinate restriction to `I` and coordinate restriction to `K` are both injective on `C`. -/
theorem exists_disjoint_card_eq_injective_restrict {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : C.IsSelfOrthogonal)
    (hd : Module.finrank (ZMod 2) C = d) :
    ∃ I K : Finset (Fin n), Disjoint I K ∧ #I = d ∧ #K = d ∧
      Function.Injective (fun c : C ↦ fun i : I ↦ (c : Fin n → ZMod 2) i) ∧
      Function.Injective (fun c : C ↦ fun k : K ↦ (c : Fin n → ZMod 2) k) := by
  obtain ⟨I, K, hdisj, hI_card, hK_card, hI, hK⟩ := exists_disjoint_finset_isInformationSet hC
  refine ⟨I, K, hdisj, hI_card.trans hd, hK_card.trans hd, ?_, ?_⟩
  · exact fun c₁ c₂ h ↦ hI.ext fun i ↦ congrFun h ⟨i.1, Finset.mem_coe.mp i.2⟩
  · exact fun c₁ c₂ h ↦ hK.ext fun k ↦ congrFun h ⟨k.1, Finset.mem_coe.mp k.2⟩

/-! ### Binary linear Hamming-weight isometries -/

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

section BinaryIsometry

variable {α β : Type*} [Fintype α] [Fintype β]

private lemma hammingNorm_pi_single_one [DecidableEq α] (i : α) :
    hammingNorm (Pi.single i (1 : ZMod 2) : α → ZMod 2) = 1 := by
  simp [hammingNorm, Finset.filter_eq']

private lemma eq_pi_single_one_of_hammingNorm_eq_one [DecidableEq β] {w : β → ZMod 2}
    (hw : hammingNorm w = 1) : ∃ j : β, w = Pi.single j 1 := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hw
  refine ⟨j, ?_⟩
  ext k
  have hmem : k ∈ Finset.univ.filter (fun x : β ↦ w x ≠ 0) ↔ k = j := by
    rw [hj, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  by_cases hkj : k = j
  · subst hkj
    have hne : w k ≠ 0 := hmem.mpr rfl
    rcases zmod2_eq_zero_or_one (w k) with h0 | h1
    · exact absurd h0 hne
    · simp [h1]
  · have hzero : w k = 0 := not_not.mp (mt hmem.mp hkj)
    simp [hkj, hzero]

/-- Every Hamming-weight-preserving `ZMod 2`-linear equivalence between finite binary coordinate
spaces is induced by a coordinate equivalence `τ : α ≃ β` satisfying `T v (τ i) = v i`. -/
theorem exists_equiv_of_hammingNorm_eq (T : (α → ZMod 2) ≃ₗ[ZMod 2] (β → ZMod 2))
    (hwt : ∀ v : α → ZMod 2, hammingNorm (T v) = hammingNorm v) :
    ∃ τ : α ≃ β, ∀ (v : α → ZMod 2) (i : α), T v (τ i) = v i := by
  classical
  have hT_single : ∀ i : α, ∃ j : β, T (Pi.single i 1) = Pi.single j 1 := fun i ↦
    eq_pi_single_one_of_hammingNorm_eq_one
      ((hwt (Pi.single i 1)).trans (hammingNorm_pi_single_one i))
  have hTsym_wt : ∀ w : β → ZMod 2, hammingNorm (T.symm w) = hammingNorm w := fun w ↦ by
    simpa using (hwt (T.symm w)).symm
  have hTsym_single : ∀ j : β, ∃ i : α, T.symm (Pi.single j 1) = Pi.single i 1 := fun j ↦
    eq_pi_single_one_of_hammingNorm_eq_one
      ((hTsym_wt (Pi.single j 1)).trans (hammingNorm_pi_single_one j))
  choose f hf using hT_single
  choose g hg using hTsym_single
  have hgf : ∀ i : α, g (f i) = i := fun i ↦ by
    have h1 : (Pi.single (g (f i)) 1 : α → ZMod 2) = Pi.single i 1 := by
      rw [← hg (f i), ← hf i, T.symm_apply_apply]
    by_contra hne
    have h0 := congrFun h1 i
    simp [hne] at h0
  have hfg : ∀ j : β, f (g j) = j := fun j ↦ by
    have h1 : (Pi.single (f (g j)) 1 : β → ZMod 2) = Pi.single j 1 := by
      rw [← hf (g j), ← hg j, T.apply_symm_apply]
    by_contra hne
    have h0 := congrFun h1 j
    simp [hne] at h0
  let τ : α ≃ β := ⟨f, g, hgf, hfg⟩
  refine ⟨τ, fun v i ↦ ?_⟩
  have hv : v = ∑ k : α, v k • (Pi.single k 1 : α → ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, hf, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · change v i * (Pi.single (τ i) 1 : β → ZMod 2) (τ i) = v i
    simp
  · intro k _ hki
    have hfk : f k ≠ f i := fun h ↦ hki (τ.injective h)
    change v k * (Pi.single (f k) 1 : β → ZMod 2) (f i) = 0
    simp [hfk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Inverse-coordinate form of `exists_equiv_of_hammingNorm_eq`: every
Hamming-weight-preserving `ZMod 2`-linear equivalence between finite binary coordinate spaces is
given on target coordinates by `T v j = v (τ.symm j)` for a coordinate equivalence `τ : α ≃ β`. -/
theorem exists_equiv_symm_of_hammingNorm_eq (T : (α → ZMod 2) ≃ₗ[ZMod 2] (β → ZMod 2))
    (hwt : ∀ v : α → ZMod 2, hammingNorm (T v) = hammingNorm v) :
    ∃ τ : α ≃ β, ∀ (v : α → ZMod 2) (j : β), T v j = v (τ.symm j) := by
  obtain ⟨τ, hτ⟩ := exists_equiv_of_hammingNorm_eq T hwt
  exact ⟨τ, fun v j ↦ by simpa using hτ v (τ.symm j)⟩

private lemma zmod2_fun_add_self {γ : Type*} (x : γ → ZMod 2) : x + x = 0 := by
  ext i
  change x i + x i = 0
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide

private lemma zmod2_fun_eq_of_add_eq_zero {γ : Type*} {x y : γ → ZMod 2} (h : x + y = 0) :
    x = y := by
  ext i
  have hi : x i + y i = 0 := congrFun h i
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy
  · rw [hx, hy]
  · rw [hx, hy] at hi
    exact absurd hi (by decide)
  · rw [hx, hy] at hi
    exact absurd hi (by decide)
  · rw [hx, hy]

/-- If a `ZMod 2`-linear equivalence `T : (α → ZMod 2) ≃ₗ[ZMod 2] (β → ZMod 2)` and shift vectors
`a : α → ZMod 2`, `b : β → ZMod 2` satisfy `hammingNorm (u + a) = hammingNorm (T u + b)` for every
`u`, then `T a = b` and there exists a coordinate equivalence `τ : α ≃ β` such that
`b (τ i) = a i` and `T u (τ i) = u i` for all `u` and `i`. -/
theorem exists_equiv_of_hammingNorm_add_eq (T : (α → ZMod 2) ≃ₗ[ZMod 2] (β → ZMod 2))
    (a : α → ZMod 2) (b : β → ZMod 2)
    (hwt : ∀ u : α → ZMod 2, hammingNorm (u + a) = hammingNorm (T u + b)) :
    T a = b ∧ ∃ τ : α ≃ β, (∀ i : α, b (τ i) = a i) ∧
      ∀ (u : α → ZMod 2) (i : α), T u (τ i) = u i := by
  have hab : T a = b := by
    have h0 : hammingNorm (T a + b) = 0 := by
      have ha := (hwt a).symm
      rwa [zmod2_fun_add_self, hammingNorm_zero] at ha
    exact zmod2_fun_eq_of_add_eq_zero (hammingNorm_eq_zero.mp h0)
  have hwt_lin : ∀ v : α → ZMod 2, hammingNorm (T v) = hammingNorm v := fun v ↦ by
    have hv := (hwt (v + a)).symm
    rw [add_assoc, zmod2_fun_add_self, add_zero, map_add, hab, add_assoc, zmod2_fun_add_self,
      add_zero] at hv
    exact hv
  obtain ⟨τ, hτ⟩ := exists_equiv_of_hammingNorm_eq T hwt_lin
  exact ⟨hab, τ, fun i ↦ hab ▸ hτ a i, hτ⟩

end BinaryIsometry

/-! ### Classical Eventown families and `m = 1` extremal characterization -/

section Basic

variable {α : Type*} [DecidableEq α]

/-- A finite family `𝒜` of finite subsets of `α` is an *Eventown family* if `#(A ∩ B)` is even
for all `A ∈ 𝒜` and `B ∈ 𝒜` (including `A = B`). -/
def IsSetEventown (𝒜 : Finset (Finset α)) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Even #(A ∩ B)

theorem isSetEventown_def (𝒜 : Finset (Finset α)) :
    IsSetEventown 𝒜 = (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Even #(A ∩ B)) := by rfl

@[simp, grind =]
theorem isSetEventown_iff {𝒜 : Finset (Finset α)} :
    IsSetEventown 𝒜 ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Even #(A ∩ B) := by rfl

/-- A set family is an Eventown family if and only if every member has even cardinality and every
pair of distinct members has an intersection of even cardinality. -/
theorem isSetEventown_iff_even_card_and_pairwise {𝒜 : Finset (Finset α)} :
    IsSetEventown 𝒜 ↔
      (∀ A ∈ 𝒜, Even #A) ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Even #(A ∩ B) := by
  rw [isSetEventown_iff]
  refine ⟨fun h ↦ ⟨fun A hA ↦ ?_, fun A hA B hB _ ↦ h A hA B hB⟩, fun ⟨hev, hpair⟩ A hA B hB ↦ ?_⟩
  · simpa using h A hA A hA
  · by_cases hAB : A = B
    · subst hAB
      simpa using hev A hA
    · exact hpair A hA B hB hAB

/-- The `ZMod 2`-valued characteristic vector of a finite set `A : Finset α`, taking value `1` on
elements of `A` and `0` outside `A`. -/
def charVecZMod2 (A : Finset α) (i : α) : ZMod 2 :=
  if i ∈ A then 1 else 0

theorem charVecZMod2_def (A : Finset α) :
    charVecZMod2 A = fun i ↦ if i ∈ A then 1 else 0 := by rfl

@[simp, grind =]
theorem charVecZMod2_apply (A : Finset α) (i : α) :
    charVecZMod2 A i = if i ∈ A then 1 else 0 := by rfl

/-- Distinct finite sets have distinct `ZMod 2`-valued characteristic vectors. -/
theorem charVecZMod2_injective : Function.Injective (charVecZMod2 (α := α)) := by
  intro A B hAB
  ext i
  have hi := congrFun hAB i
  simp only [charVecZMod2_apply] at hi
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp_all

end Basic

/-- The bijection between finite subsets of a finite type `α` and binary words `α → ZMod 2` via
characteristic vectors. -/
def charVecZMod2Equiv (α : Type*) [Fintype α] [DecidableEq α] :
    Finset α ≃ (α → ZMod 2) where
  toFun := charVecZMod2
  invFun v := Finset.univ.filter fun i ↦ v i ≠ 0
  left_inv A := by
    ext i
    simp
  right_inv v := by
    ext i
    simp only [charVecZMod2_apply, mem_filter, mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h]

section Fintype

variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp, grind =]
theorem charVecZMod2Equiv_apply (A : Finset α) :
    charVecZMod2Equiv α A = charVecZMod2 A := by rfl

@[simp, grind =]
theorem charVecZMod2Equiv_symm_apply (v : α → ZMod 2) :
    (charVecZMod2Equiv α).symm v = Finset.univ.filter fun i ↦ v i ≠ 0 := by rfl

/-- The Hamming weight of the binary characteristic vector of `A` equals `#A`. -/
@[simp, grind =]
theorem hammingNorm_charVecZMod2 (A : Finset α) :
    hammingNorm (charVecZMod2 A) = #A := by
  simp [hammingNorm]

/-- The standard dot product over `ZMod 2` of two characteristic vectors equals the cardinality of
the set intersection modulo `2`. -/
@[simp, grind =]
theorem charVecZMod2_dotProduct (A B : Finset α) :
    charVecZMod2 A ⬝ᵥ charVecZMod2 B = (#(A ∩ B) : ZMod 2) := by
  rw [TauCeti.dotProduct_eq_card_support_inter]
  congr 1
  congr 1
  ext i
  simp

private lemma isSelfOrthogonal_span_charVecZMod2 {𝒜 : Finset (Finset α)}
    (h𝒜 : IsSetEventown 𝒜) :
    (Submodule.span (ZMod 2) (charVecZMod2 '' (𝒜 : Set (Finset α)))).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le, Submodule.span_le]
  rintro _ ⟨B, hB, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
  rintro _ ⟨A, hA, rfl⟩
  rw [charVecZMod2_dotProduct, ZMod.natCast_eq_zero_iff_even]
  exact h𝒜 A hA B hB

private lemma card_filter_mem_submodule_zmod2 (C : Submodule (ZMod 2) (α → ZMod 2))
    [DecidablePred (· ∈ C)] :
    #(Finset.univ.filter (· ∈ C)) = 2 ^ Module.finrank (ZMod 2) C := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C), Nat.card_zmod]

/-- **Berlekamp–Graver Classical Eventown Bound**: every Eventown family of subsets of a finite
type `α` has cardinality at most `2 ^ (Fintype.card α / 2)`. -/
theorem IsSetEventown.card_le_two_pow_div_two {𝒜 : Finset (Finset α)} (h𝒜 : IsSetEventown 𝒜) :
    #𝒜 ≤ 2 ^ (Fintype.card α / 2) := by
  classical
  let C : Submodule (ZMod 2) (α → ZMod 2) :=
    Submodule.span (ZMod 2) (charVecZMod2 '' (𝒜 : Set (Finset α)))
  have hC : C.IsSelfOrthogonal := isSelfOrthogonal_span_charVecZMod2 h𝒜
  have hdim : Module.finrank (ZMod 2) C ≤ Fintype.card α / 2 := by
    have h2 := hC.two_mul_finrank_le_card
    omega
  have hsub : 𝒜.image charVecZMod2 ⊆ Finset.univ.filter (· ∈ C) := by
    intro v hv
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Submodule.subset_span ⟨A, hA, rfl⟩
  calc
    #𝒜 = #(𝒜.image charVecZMod2) := (Finset.card_image_of_injective 𝒜 charVecZMod2_injective).symm
    _ ≤ #(Finset.univ.filter (· ∈ C)) := Finset.card_le_card hsub
    _ = 2 ^ Module.finrank (ZMod 2) C := card_filter_mem_submodule_zmod2 C
    _ ≤ 2 ^ (Fintype.card α / 2) := Nat.pow_le_pow_right (by decide) hdim

/-- **Self-orthogonal code characterization of classical extremal Eventown families**: a set family
`𝒜 : Finset (Finset α)` is an Eventown family of maximum cardinality `2 ^ (Fintype.card α / 2)` if
and only if its characteristic vectors form a self-orthogonal subspace of `α → ZMod 2` of dimension
`Fintype.card α / 2`. -/
theorem isSetEventown_and_card_eq_iff_exists_isSelfOrthogonal {𝒜 : Finset (Finset α)} :
    IsSetEventown 𝒜 ∧ #𝒜 = 2 ^ (Fintype.card α / 2) ↔
      ∃ C : Submodule (ZMod 2) (α → ZMod 2),
        C.IsSelfOrthogonal ∧
        Module.finrank (ZMod 2) C = Fintype.card α / 2 ∧
        ∀ A : Finset α, A ∈ 𝒜 ↔ charVecZMod2 A ∈ C := by
  classical
  constructor
  · rintro ⟨h𝒜, hcard⟩
    let C : Submodule (ZMod 2) (α → ZMod 2) :=
      Submodule.span (ZMod 2) (charVecZMod2 '' (𝒜 : Set (Finset α)))
    have hC : C.IsSelfOrthogonal := isSelfOrthogonal_span_charVecZMod2 h𝒜
    have hdim_le : Module.finrank (ZMod 2) C ≤ Fintype.card α / 2 := by
      have h2 := hC.two_mul_finrank_le_card
      omega
    have hsub : 𝒜.image charVecZMod2 ⊆ Finset.univ.filter (· ∈ C) := by
      intro v hv
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Submodule.subset_span ⟨A, hA, rfl⟩
    have hcard_img : #(𝒜.image charVecZMod2) = 2 ^ (Fintype.card α / 2) := by
      rw [Finset.card_image_of_injective 𝒜 charVecZMod2_injective, hcard]
    have hcard_C : #(Finset.univ.filter (· ∈ C)) = 2 ^ Module.finrank (ZMod 2) C :=
      card_filter_mem_submodule_zmod2 C
    have hle1 : 2 ^ (Fintype.card α / 2) ≤ 2 ^ Module.finrank (ZMod 2) C := by
      rw [← hcard_img, ← hcard_C]
      exact Finset.card_le_card hsub
    have hle2 : 2 ^ Module.finrank (ZMod 2) C ≤ 2 ^ (Fintype.card α / 2) :=
      Nat.pow_le_pow_right (by decide) hdim_le
    have hpow_eq : 2 ^ Module.finrank (ZMod 2) C = 2 ^ (Fintype.card α / 2) :=
      le_antisymm hle2 hle1
    have hdim_eq : Module.finrank (ZMod 2) C = Fintype.card α / 2 :=
      Nat.pow_right_injective (le_refl 2) hpow_eq
    have heq : 𝒜.image charVecZMod2 = Finset.univ.filter (· ∈ C) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_C, hcard_img, hpow_eq])
    refine ⟨C, hC, hdim_eq, fun A ↦ ?_⟩
    have hiff : charVecZMod2 A ∈ 𝒜.image charVecZMod2 ↔
        charVecZMod2 A ∈ Finset.univ.filter (· ∈ C) := by rw [heq]
    simpa [charVecZMod2_injective.eq_iff] using hiff
  · rintro ⟨C, hC, hdim, hmem⟩
    refine ⟨?_, ?_⟩
    · rw [isSetEventown_iff]
      intro A hA B hB
      have horth := Submodule.isSelfOrthogonal_iff.mp hC
        (charVecZMod2 A) ((hmem A).mp hA) (charVecZMod2 B) ((hmem B).mp hB)
      rwa [charVecZMod2_dotProduct, ZMod.natCast_eq_zero_iff_even] at horth
    · have heq : 𝒜.image charVecZMod2 = Finset.univ.filter (· ∈ C) := by
        ext v
        obtain ⟨A, rfl⟩ := (charVecZMod2Equiv α).surjective v
        simp [charVecZMod2_injective.eq_iff, hmem]
      rw [← Finset.card_image_of_injective 𝒜 charVecZMod2_injective, heq,
        card_filter_mem_submodule_zmod2 C, hdim]

end Fintype

section PairedAndWitness

private def pairBlock (n : ℕ) (p : Fin (n / 2)) : Finset (Fin n) :=
  {⟨2 * p.val, by omega⟩, ⟨2 * p.val + 1, by omega⟩}

private lemma mem_pairBlock_iff {n : ℕ} {p : Fin (n / 2)} {i : Fin n} :
    i ∈ pairBlock n p ↔ i.val = 2 * p.val ∨ i.val = 2 * p.val + 1 := by
  simp [pairBlock, Fin.ext_iff]

private lemma card_pairBlock (n : ℕ) (p : Fin (n / 2)) : #(pairBlock n p) = 2 := by
  rw [pairBlock, Finset.card_pair]
  intro h
  have hv := congrArg Fin.val h
  dsimp only at hv
  omega

private lemma disjoint_pairBlock {n : ℕ} {p q : Fin (n / 2)} (hpq : p ≠ q) :
    Disjoint (pairBlock n p) (pairBlock n q) := by
  refine Finset.disjoint_left.mpr fun i hip hiq ↦ hpq ?_
  rw [mem_pairBlock_iff] at hip hiq
  ext
  omega

private lemma biUnion_pairBlock_inter (n : ℕ) (S T : Finset (Fin (n / 2))) :
    (S.biUnion (pairBlock n)) ∩ (T.biUnion (pairBlock n)) = (S ∩ T).biUnion (pairBlock n) := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_biUnion, mem_pairBlock_iff]
  constructor
  · rintro ⟨⟨p, hpS, hip⟩, ⟨q, hqT, hiq⟩⟩
    have hpq : p = q := by
      ext
      omega
    subst hpq
    exact ⟨p, ⟨hpS, hqT⟩, hip⟩
  · rintro ⟨p, ⟨hpS, hpT⟩, hip⟩
    exact ⟨⟨p, hpS, hip⟩, ⟨p, hpT, hip⟩⟩

private lemma card_biUnion_pairBlock (n : ℕ) (S : Finset (Fin (n / 2))) :
    #(S.biUnion (pairBlock n)) = 2 * #S := by
  rw [Finset.card_biUnion (fun p _ q _ hpq ↦ disjoint_pairBlock hpq)]
  simp [card_pairBlock, Nat.mul_comm]

private lemma biUnion_pairBlock_injective (n : ℕ) :
    Function.Injective (fun S : Finset (Fin (n / 2)) ↦ S.biUnion (pairBlock n)) := by
  intro S T hST
  dsimp only at hST
  ext p
  let i : Fin n := ⟨2 * p.val, by omega⟩
  have hi : i ∈ S.biUnion (pairBlock n) ↔ i ∈ T.biUnion (pairBlock n) := by rw [hST]
  have hmem (U : Finset (Fin (n / 2))) : i ∈ U.biUnion (pairBlock n) ↔ p ∈ U := by
    simp only [Finset.mem_biUnion, mem_pairBlock_iff, i]
    constructor
    · rintro ⟨q, hqU, hq⟩
      have hpq : p = q := by
        ext
        omega
      rwa [hpq]
    · exact fun hpU ↦ ⟨p, hpU, Or.inl rfl⟩
  rwa [hmem S, hmem T] at hi

/-- The standard paired-unions Eventown family on `Fin n`, consisting of all unions of the
disjoint coordinate pairs `{2 * p, 2 * p + 1}` for `p < n / 2`. -/
def pairedEventownFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin (n / 2))).powerset.image fun S ↦
    S.biUnion fun p ↦ {⟨2 * p.val, by omega⟩, ⟨2 * p.val + 1, by omega⟩}

theorem pairedEventownFamily_def (n : ℕ) :
    pairedEventownFamily n =
      (Finset.univ : Finset (Fin (n / 2))).powerset.image fun S ↦
        S.biUnion fun p ↦ {⟨2 * p.val, by omega⟩, ⟨2 * p.val + 1, by omega⟩} := by rfl

private lemma pairBlock_mem_pairedEventownFamily (n : ℕ) (p : Fin (n / 2)) :
    pairBlock n p ∈ pairedEventownFamily n := by
  rw [pairedEventownFamily_def]
  refine Finset.mem_image.mpr ⟨{p}, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
  simp [pairBlock]

/-- For every `n`, `pairedEventownFamily n` is an Eventown family on `Fin n`. -/
theorem isSetEventown_pairedEventownFamily (n : ℕ) :
    IsSetEventown (pairedEventownFamily n) := by
  rw [isSetEventown_iff]
  intro A hA B hB
  simp only [pairedEventownFamily, Finset.mem_image] at hA hB
  obtain ⟨S, _, rfl⟩ := hA
  obtain ⟨T, _, rfl⟩ := hB
  change Even #((S.biUnion (pairBlock n)) ∩ (T.biUnion (pairBlock n)))
  rw [biUnion_pairBlock_inter, card_biUnion_pairBlock]
  exact even_two_mul _

/-- The paired-unions Eventown family on `Fin n` attains the classical Berlekamp–Graver bound
`2 ^ (n / 2)`. -/
@[simp, grind =]
theorem card_pairedEventownFamily (n : ℕ) :
    #(pairedEventownFamily n) = 2 ^ (n / 2) := by
  change #((Finset.univ : Finset (Fin (n / 2))).powerset.image
    (fun S ↦ S.biUnion (pairBlock n))) = 2 ^ (n / 2)
  rw [Finset.card_image_of_injective _ (biUnion_pairBlock_injective n), Finset.card_powerset,
    Finset.card_univ, Fintype.card_fin]

private def simplexGen0 : Fin 7 → ZMod 2 := ![1, 1, 1, 1, 0, 0, 0]
private def simplexGen1 : Fin 7 → ZMod 2 := ![0, 0, 1, 1, 1, 1, 0]
private def simplexGen2 : Fin 7 → ZMod 2 := ![1, 0, 1, 0, 1, 0, 1]

private def simplexMap : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2) where
  toFun u := u 0 • simplexGen0 + u 1 • simplexGen1 + u 2 • simplexGen2
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c u := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma simplexMap_injective : Function.Injective simplexMap := by
  intro u v huv
  have h1 := congrFun huv 1
  have h5 := congrFun huv 5
  have h6 := congrFun huv 6
  simp only [simplexMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    simplexGen0, simplexGen1, simplexGen2] at h1 h5 h6
  ext j
  fin_cases j
  · simpa using h1
  · simpa using h5
  · simpa using h6

private lemma range_simplexMap_eq_span :
    LinearMap.range simplexMap =
      Submodule.span (ZMod 2) {simplexGen0, simplexGen1, simplexGen2} := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
      (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨![1, 0, 0], by ext i; fin_cases i <;> decide⟩
    · exact ⟨![0, 1, 0], by ext i; fin_cases i <;> decide⟩
    · exact ⟨![0, 0, 1], by ext i; fin_cases i <;> decide⟩

/-- On `Fin 7`, the `[7, 3, 4]_2` binary simplex code spanned by `![1, 1, 1, 1, 0, 0, 0]`,
`![0, 0, 1, 1, 1, 1, 0]`, and `![1, 0, 1, 0, 1, 0, 1]` yields an extremal Eventown family `𝒜` of
size `2 ^ (7 / 2) = 8` whose nonempty members all have cardinality `4`, so `𝒜` is not equivalent
under any ground-set permutation to `pairedEventownFamily 7`. -/
theorem exists_isSetEventown_card_eq_not_paired_fin_seven :
    ∃ 𝒜 : Finset (Finset (Fin 7)),
      IsSetEventown 𝒜 ∧
      #𝒜 = 2 ^ (7 / 2) ∧
      (∀ A ∈ 𝒜, A.Nonempty → #A = 4) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 7),
          𝒜.image (fun A ↦ A.image σ) = pairedEventownFamily 7 := by
  classical
  let C : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
    Submodule.span (ZMod 2) {simplexGen0, simplexGen1, simplexGen2}
  let 𝒜 : Finset (Finset (Fin 7)) :=
    Finset.univ.filter fun A : Finset (Fin 7) ↦ charVecZMod2 A ∈ C
  have hC_de : TauCeti.BinaryCode.IsDoublyEven C := by
    rw [TauCeti.BinaryCode.isDoublyEven_span_iff]
    refine ⟨?_, ?_⟩
    · rintro x (rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> decide
  have hC_orth : C.IsSelfOrthogonal := hC_de.isSelfOrthogonal
  have hC_eq : C = LinearMap.range simplexMap := range_simplexMap_eq_span.symm
  have hC_dim : Module.finrank (ZMod 2) C = Fintype.card (Fin 7) / 2 := by
    rw [hC_eq, LinearMap.finrank_range_of_inj simplexMap_injective,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin]
  have hmem : ∀ A : Finset (Fin 7), A ∈ 𝒜 ↔ charVecZMod2 A ∈ C := fun A ↦ by
    simp [𝒜]
  obtain ⟨h𝒜_ev, h𝒜_card⟩ :=
    isSetEventown_and_card_eq_iff_exists_isSelfOrthogonal.mpr ⟨C, hC_orth, hC_dim, hmem⟩
  rw [Fintype.card_fin] at h𝒜_card
  have h𝒜_wt : ∀ A ∈ 𝒜, A.Nonempty → #A = 4 := by
    intro A hA hne
    have hAC : charVecZMod2 A ∈ C := (hmem A).mp hA
    have hdvd : 4 ∣ #A := by
      simpa [hammingNorm_charVecZMod2] using TauCeti.BinaryCode.isDoublyEven_iff.mp hC_de _ hAC
    have hpos : 0 < #A := hne.card_pos
    have hle : #A ≤ 7 := by simpa using Finset.card_le_univ A
    omega
  refine ⟨𝒜, h𝒜_ev, h𝒜_card, h𝒜_wt, ?_⟩
  rintro ⟨σ, hσ⟩
  let P₀ : Finset (Fin 7) := pairBlock 7 ⟨0, by decide⟩
  have hP₀_mem : P₀ ∈ pairedEventownFamily 7 := pairBlock_mem_pairedEventownFamily 7 ⟨0, by decide⟩
  rw [← hσ] at hP₀_mem
  obtain ⟨A, hA, hAσ⟩ := Finset.mem_image.mp hP₀_mem
  have hA_card : #A = 2 := by
    have h1 : #(A.image σ) = #P₀ := congrArg Finset.card hAσ
    rwa [Finset.card_image_of_injective A σ.injective, card_pairBlock] at h1
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hA_four : #A = 4 := h𝒜_wt A hA hA_ne
  omega

end PairedAndWitness

end Papers.arxiv_2610_21636
