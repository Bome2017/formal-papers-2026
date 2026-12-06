module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, "On a theorem of Artin and
   the dimension of the space spanned by the rational valued characters of a group",
   arXiv:2601.12185 (v3), https://arxiv.org/abs/2601.12185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2601_12185.Basic
import TauCeti.GroupTheory.ArtinCoefficient
import TauCeti.RepresentationTheory.Induction.Artin.Basic
import TauCeti.RepresentationTheory.Induction.ClassFunction
import TauCeti.RepresentationTheory.Induction.Spanning

/-!
# Artin's Theorem (Isaacs' and Serre's Versions)

This module formalizes the Möbius-inversion proof of Isaacs' version of Artin's theorem
(Theorem 1, `artinandncc_2026_Oct_2026.tex:94-98` of `arXiv:2601.12185v3`) as well as Serre's
covering version of Artin's theorem from Section 1 of the paper.

## Main declarations

- `Papers.arxiv_2601_12185.normalizer_le_normalizer_of_le_of_isCyclic`: every subgroup of a
  finite cyclic subgroup $H \le G$ is normalized by $N_G(H)$.
- `Papers.arxiv_2601_12185.natCard_normalizer_nsmul_conjZPowersIndicator`: the Möbius-inversion
  identity $|N_G(H)| \Phi_{[H]} = \sum_{K \le H} \mu(|H:K|) |K| (1_K)^G$.
- `Papers.arxiv_2601_12185.conjZPowersIndicator_mem_rationalCharacterSpan` and
  `Papers.arxiv_2601_12185.mem_rationalCharacterSpan_of_mem_virtualCharacters`: the indicator
  functions $\Phi_o$ and all rational-valued virtual characters lie in `rationalCharacterSpan G`.
- `Papers.arxiv_2601_12185.isaacs_artin_theorem` and
  `Papers.arxiv_2601_12185.isaacs_artin_theorem_virtual`: **Theorem 1**
  (`artinandncc_2026_Oct_2026.tex:94-98`), expressing every rational-valued character (and virtual
  character) as $\sum_{H \text{ cyclic}} \frac{a_H}{|N_G(H) : H|} (1_H)^G$ with
  $a_H \in \mathbb{Z}$.
- `Papers.arxiv_2601_12185.serre_artin_theorem`: **Theorem 4**
  (`artinandncc_2026_Oct_2026.tex:123-125`, Serre's version of Artin's theorem), characterizing
  subgroups $H_1, \dots, H_n$ covering $G$ up to conjugacy by every character of $G$ being a
  $\mathbb{Q}$-linear combination of characters induced from the $H_i$.

## Source correspondence

- `artinandncc_2026_Oct_2026.tex` (`arXiv:2601.12185v3`):
  - Section 1, Theorem 1 (`artinandncc_2026_Oct_2026.tex:94-98`): `isaacs_artin_theorem`.
  - Section 1, Theorem 4 (`artinandncc_2026_Oct_2026.tex:123-125`): `serre_artin_theorem`.
  - Section 2 (`artinandncc_2026_Oct_2026.tex:148-154`):
    `natCard_normalizer_nsmul_conjZPowersIndicator`,
    `conjZPowersIndicator_mem_rationalCharacterSpan`.
-/

public section

open scoped ArithmeticFunction.Moebius Pointwise

namespace Papers.arxiv_2601_12185

open TauCeti

section NormalizerAndMoebius

variable {G : Type*} [Group G] [Finite G]

/-- Every subgroup $K$ of a finite cyclic subgroup $H \le G$ is characteristic in $H$, and hence
$N_G(H) \le N_G(K)$. -/
theorem normalizer_le_normalizer_of_le_of_isCyclic {K H : Subgroup G} (hKH : K ≤ H)
    (hH : IsCyclic H) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (K : Set G) := by
  intro g hg
  have hnormH : MulAut.conj g • H = H := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : (MulAut.conj g)⁻¹ • x = g⁻¹ * x * g := by simp [MulAut.smul_def]
    rw [hinv]
    have hmem := (Subgroup.mem_normalizer_iff.mp hg) x
    constructor
    · intro hx
      have h1 := ((Subgroup.mem_normalizer_iff.mp hg) (g⁻¹ * x * g)).mp hx
      have hmul : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
      rwa [hmul] at h1
    · intro hx
      have hg1 : g⁻¹ ∈ Subgroup.normalizer (H : Set G) := Subgroup.inv_mem _ hg
      have h1 := ((Subgroup.mem_normalizer_iff.mp hg1) x).mp hx
      have hmul : g⁻¹ * x * (g⁻¹)⁻¹ = g⁻¹ * x * g := by group
      rwa [hmul] at h1
  have hgK_le : MulAut.conj g • K ≤ H := by
    calc MulAut.conj g • K ≤ MulAut.conj g • H :=
          Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hKH
      _ = H := hnormH
  let K₁ : Subgroup H := K.subgroupOf H
  let K₂ : Subgroup H := (MulAut.conj g • K).subgroupOf H
  have hcard1 : Nat.card K₁ = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  have hcard2 : Nat.card K₂ = Nat.card K := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hgK_le).toEquiv]
    exact (Subgroup.IsConjugate.card_eq ⟨g, rfl⟩).symm
  have hidx1 : K₁.index * Nat.card K₁ = Nat.card H := Subgroup.index_mul_card K₁
  have hidx2 : K₂.index * Nat.card K₂ = Nat.card H := Subgroup.index_mul_card K₂
  have hidx : K₁.index = K₂.index := by
    have hmul : K₁.index * Nat.card K = K₂.index * Nat.card K := by
      calc K₁.index * Nat.card K = K₁.index * Nat.card K₁ := by rw [hcard1]
        _ = Nat.card H := hidx1
        _ = K₂.index * Nat.card K₂ := hidx2.symm
        _ = K₂.index * Nat.card K := by rw [hcard2]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hsub_eq : K₁ = K₂ := IsCyclic.subgroup_eq_iff_index_eq.mpr hidx
  have hK_eq : K = MulAut.conj g • K :=
    (Subgroup.map_subgroupOf_eq_of_le hKH).symm.trans
      ((congrArg (Subgroup.map H.subtype) hsub_eq).trans
        (Subgroup.map_subgroupOf_eq_of_le hgK_le))
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hx' : g * x * g⁻¹ ∈ MulAut.conj g • K := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have hinv : (MulAut.conj g)⁻¹ • (g * x * g⁻¹) = x := by
        simp [MulAut.smul_def]
        group
      rwa [hinv]
    exact hK_eq ▸ hx'
  · intro hx
    have hx' : g * x * g⁻¹ ∈ MulAut.conj g • K := hK_eq ▸ hx
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx'
    have hinv : (MulAut.conj g)⁻¹ • (g * x * g⁻¹) = x := by
      simp [MulAut.smul_def]
      group
    rwa [hinv] at hx'

/-- For any subgroup $H \le G$ of a finite group $G$, the relative index $|N_G(H) : H|$ is
positive. -/
lemma relIndex_normalizer_pos (H : Subgroup G) :
    0 < H.relIndex (Subgroup.normalizer (H : Set G)) := by
  change 0 < (H.subgroupOf (Subgroup.normalizer (H : Set G))).index
  exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

/-- The Möbius-inversion identity expressing $|N_G(H)| \Phi_{[H]}$ as an integral linear
combination of the permutation characters $|K| (1_K)^G$ over $K \le H$. -/
theorem natCard_normalizer_nsmul_conjZPowersIndicator (H : Subgroup G) (hH : IsCyclic H) :
    Nat.card (Subgroup.normalizer (H : Set G)) •
        conjZPowersIndicator (cyclicOrbitTypeMk H hH) =
      ∑ᶠ (K : Subgroup G) (_ : K ≤ H),
        (μ (K.relIndex H) * (Nat.card K : ℤ)) • indTrivial K := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  have hfin : ∑ᶠ (K : Subgroup G) (_ : K ≤ H),
      (μ (K.relIndex H) * (Nat.card K : ℤ)) • indTrivial K =
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ K ≤ H),
        (μ (K.relIndex H) * (Nat.card K : ℤ)) • indTrivial K :=
    finsum_cond_eq_sum_of_cond_iff _ (by simp)
  rw [hfin, ← Nat.cast_smul_eq_nsmul ℂ]
  ext g
  rw [SetLike.val_smul, Pi.smul_apply, conjZPowersIndicator_apply, Submodule.coe_sum,
    Finset.sum_apply]
  have hterm (K : Subgroup G) :
      (((μ (K.relIndex H) * (Nat.card K : ℤ)) • indTrivial K).1 g) =
        ∑ x : G, if x⁻¹ * g * x ∈ K then (μ (K.relIndex H) : ℂ) else 0 := by
    have hsmul : (((μ (K.relIndex H) * (Nat.card K : ℤ)) • indTrivial K).1 g) =
        (μ (K.relIndex H) : ℂ) * ((Nat.card K : ℂ) * (indTrivial K).1 g) := by
      rw [← Int.cast_smul_eq_zsmul ℂ, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_natCast, mul_assoc]
    have hnat : (Nat.card K : ℂ) * (indTrivial K).1 g =
        ∑ x : G, if x⁻¹ * g * x ∈ K then (1 : ℂ) else 0 := by
      have hsub := Subgroup.natCard_nsmul_indClassFun K (f := fun _ : K ↦ (1 : ℂ))
        (fun _ _ ↦ rfl) g
      have hcoe : (indTrivial K).1 g = Subgroup.indClassFun K (fun _ : K ↦ (1 : ℂ)) g := by
        rw [indTrivial_def, Subgroup.indClassFunction_apply]
        congr 2
        funext x
        exact trivialClassFunction_apply K x
      rw [hcoe]
      simpa only [nsmul_eq_mul, Nat.cast_sum, dite_eq_ite] using hsub
    rw [hsmul, hnat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner (x : G) :
      (∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ K ≤ H),
        if x⁻¹ * g * x ∈ K then (μ (K.relIndex H) : ℂ) else 0) =
        if Subgroup.zpowers (x⁻¹ * g * x) = H then (1 : ℂ) else 0 := by
    have hfilt : (∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ K ≤ H),
        if x⁻¹ * g * x ∈ K then μ (K.relIndex H) else 0) =
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦
          Subgroup.zpowers (x⁻¹ * g * x) ≤ K ∧ K ≤ H), μ (K.relIndex H) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext K
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.zpowers_le]
      tauto
    have hmoeb : (∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦
        Subgroup.zpowers (x⁻¹ * g * x) ≤ K ∧ K ≤ H), μ (K.relIndex H)) =
        if Subgroup.zpowers (x⁻¹ * g * x) = H then (1 : ℤ) else 0 := by
      have hfin_m : (∑ᶠ (K : Subgroup G) (_ : Subgroup.zpowers (x⁻¹ * g * x) ≤ K ∧ K ≤ H),
          μ (K.relIndex H)) =
          ∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦
            Subgroup.zpowers (x⁻¹ * g * x) ≤ K ∧ K ≤ H), μ (K.relIndex H) :=
        finsum_cond_eq_sum_of_cond_iff _ (by simp)
      rw [← hfin_m]
      exact TauCeti.sum_moebius_relIndex (E := Subgroup.zpowers (x⁻¹ * g * x)) hH
    have hcast : (∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ K ≤ H),
        if x⁻¹ * g * x ∈ K then (μ (K.relIndex H) : ℂ) else 0) =
        ((∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ K ≤ H),
          if x⁻¹ * g * x ∈ K then μ (K.relIndex H) else 0 : ℤ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      split_ifs <;> simp
    rw [hcast, hfilt, hmoeb]
    split_ifs <;> simp
  simp_rw [hinner]
  have hcard_sum : (∑ x : G, if Subgroup.zpowers (x⁻¹ * g * x) = H then (1 : ℂ) else 0) =
      (Nat.card {x : G // Subgroup.zpowers (x⁻¹ * g * x) = H} : ℂ) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_sum, smul_eq_mul]
  by_cases hg : g ∈ conjZPowersClass (cyclicOrbitTypeMk H hH)
  · rw [ite_eq_left hg, mul_one]
    rw [mem_conjZPowersClass_iff, cyclicOrbitOf_def, cyclicOrbitTypeMk_eq_iff,
      Subgroup.isConjugate_iff] at hg
    obtain ⟨y, hy⟩ := hg
    have hx0 : Subgroup.zpowers (y * g * y⁻¹) = H := by
      rw [← hy]
      ext z
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have hz : (MulAut.conj y)⁻¹ • z = y⁻¹ * z * y := by simp [MulAut.smul_def]
      rw [hz]
      simp only [Subgroup.mem_zpowers_iff]
      refine exists_congr fun k ↦ ?_
      have hconj : (y * g * y⁻¹) ^ k = y * g ^ k * y⁻¹ := by
        rw [← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
      rw [hconj]
      constructor
      · intro hk; rw [← hk]; group
      · intro hk; rw [hk]; group
    let x₀ : G := y⁻¹
    have hx0' : Subgroup.zpowers (x₀⁻¹ * g * x₀) = H := by simpa [x₀] using hx0
    have heqv_cond : ∀ x : G,
        Subgroup.zpowers (x⁻¹ * g * x) = H ↔
          x₀⁻¹ * x ∈ Subgroup.normalizer (H : Set G) := by
      intro x
      have hconj : x⁻¹ * g * x = (x₀⁻¹ * x)⁻¹ * (x₀⁻¹ * g * x₀) * (x₀⁻¹ * x) := by group
      have hzp : Subgroup.zpowers ((x₀⁻¹ * x)⁻¹ * (x₀⁻¹ * g * x₀) * (x₀⁻¹ * x)) =
          MulAut.conj (x₀⁻¹ * x)⁻¹ • Subgroup.zpowers (x₀⁻¹ * g * x₀) := by
        ext z
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hz : (MulAut.conj (x₀⁻¹ * x)⁻¹)⁻¹ • z = (x₀⁻¹ * x) * z * (x₀⁻¹ * x)⁻¹ := by
          simp [MulAut.smul_def, ← map_inv, MulAut.conj_apply]
          group
        rw [hz]
        simp only [Subgroup.mem_zpowers_iff]
        refine exists_congr fun k ↦ ?_
        have hmul : ((x₀⁻¹ * x)⁻¹ * (x₀⁻¹ * g * x₀) * (x₀⁻¹ * x)) ^ k =
            (x₀⁻¹ * x)⁻¹ * (x₀⁻¹ * g * x₀) ^ k * (x₀⁻¹ * x) := by
          have hc := conj_zpow (i := k) (a := (x₀⁻¹ * x)⁻¹) (b := x₀⁻¹ * g * x₀)
          simpa [inv_inv] using hc
        rw [hmul]
        constructor
        · intro hk; rw [← hk]; group
        · intro hk; rw [hk]; group
      rw [hconj, hzp, hx0']
      constructor
      · intro hnorm
        have hinv : (x₀⁻¹ * x)⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
          rw [Subgroup.mem_normalizer_iff]
          intro w
          have hw : (x₀⁻¹ * x)⁻¹ * w * ((x₀⁻¹ * x)⁻¹)⁻¹ ∈ H ↔ w ∈ H := by
            have := SetLike.ext_iff.mp hnorm ((x₀⁻¹ * x)⁻¹ * w * (x₀⁻¹ * x))
            simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
              MulAut.conj_apply, mul_assoc] using this.symm
          simpa [inv_inv] using hw.symm
        simpa using Subgroup.inv_mem _ hinv
      · intro hnorm
        ext z
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hz : (MulAut.conj (x₀⁻¹ * x)⁻¹)⁻¹ • z = (x₀⁻¹ * x) * z * (x₀⁻¹ * x)⁻¹ := by
          simp [MulAut.smul_def, ← map_inv, MulAut.conj_apply]
          group
        rw [hz]
        exact (Subgroup.mem_normalizer_iff.mp hnorm z).symm
    let e : {x : G // Subgroup.zpowers (x⁻¹ * g * x) = H} ≃
        Subgroup.normalizer (H : Set G) :=
      { toFun x := ⟨x₀⁻¹ * x.1, (heqv_cond x.1).mp x.2⟩
        invFun n := ⟨x₀ * n.1, (heqv_cond (x₀ * n.1)).mpr (by simp [n.2])⟩
        left_inv x := Subtype.ext (by simp)
        right_inv n := Subtype.ext (by simp) }
    rw [Nat.card_congr e]
  · rw [ite_eq_right hg, mul_zero]
    have hempty : IsEmpty {x : G // Subgroup.zpowers (x⁻¹ * g * x) = H} := by
      refine ⟨fun ⟨x, hx⟩ ↦ hg ?_⟩
      rw [mem_conjZPowersClass_iff, cyclicOrbitOf_def, cyclicOrbitTypeMk_eq_iff,
        Subgroup.isConjugate_iff]
      refine ⟨x⁻¹, ?_⟩
      rw [← hx]
      ext z
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have hz : (MulAut.conj x⁻¹)⁻¹ • z = x * z * x⁻¹ := by
        simp [MulAut.smul_def, ← map_inv, MulAut.conj_apply]
      rw [hz]
      simp only [Subgroup.mem_zpowers_iff]
      refine exists_congr fun k ↦ ?_
      have hmul : (x⁻¹ * g * x) ^ k = x⁻¹ * g ^ k * x := by
        have hc := conj_zpow (i := k) (a := x⁻¹) (b := g)
        simpa [inv_inv] using hc
      rw [hmul]
      constructor
      · intro hk; rw [hk]; group
      · intro hk; rw [← hk]; group
    rw [Nat.card_eq_fintype_card, @Fintype.card_eq_zero _ _ hempty]
    simp

/-- Every indicator function $\Phi_o$ of a conjugacy class of cyclic subgroups lies in
`rationalCharacterSpan G`. -/
theorem conjZPowersIndicator_mem_rationalCharacterSpan (o : CyclicOrbitType G) :
    conjZPowersIndicator o ∈ rationalCharacterSpan G := by
  obtain ⟨H, hH, rfl⟩ := exists_rep_cyclicOrbitType o
  have hid := natCard_normalizer_nsmul_conjZPowersIndicator H hH
  have hmem_rhs : (∑ᶠ (K : Subgroup G) (_ : K ≤ H),
      (μ (K.relIndex H) * (Nat.card K : ℤ)) • indTrivial K) ∈ rationalCharacterSpan G := by
    classical
    let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
    rw [finsum_cond_eq_sum_of_cond_iff
      (f := fun K : Subgroup G ↦ (μ (K.relIndex H) * (Nat.card K : ℤ)) • indTrivial K)
      (t := Finset.univ.filter (fun K : Subgroup G ↦ K ≤ H)) (by simp)]
    refine Submodule.sum_mem _ fun K _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℂ]
    exact Submodule.smul_mem _ _ (indTrivial_mem_rationalCharacterSpan K)
  rw [← hid] at hmem_rhs
  have hpos : (Nat.card (Subgroup.normalizer (H : Set G)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsmul : ((Nat.card (Subgroup.normalizer (H : Set G)) : ℂ)⁻¹ •
      (Nat.card (Subgroup.normalizer (H : Set G)) •
        conjZPowersIndicator (cyclicOrbitTypeMk H hH))) =
      conjZPowersIndicator (cyclicOrbitTypeMk H hH) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  rw [← hsmul]
  exact Submodule.smul_mem _ _ hmem_rhs

/-- Every rational-valued virtual character lies in `rationalCharacterSpan G`. -/
theorem mem_rationalCharacterSpan_of_mem_virtualCharacters {f : ClassFunction ℂ G}
    (hf : (f : G → ℂ) ∈ virtualCharacters ℂ G) (hrat : IsRationalValued f.1) :
    f ∈ rationalCharacterSpan G := by
  obtain ⟨m, rfl⟩ := exists_int_comb_conjZPowersIndicator hf hrat
  exact Submodule.sum_mem _ fun o _ ↦
    Submodule.smul_mem _ _ (conjZPowersIndicator_mem_rationalCharacterSpan o)

end NormalizerAndMoebius

section IsaacsArtin

variable {G : Type*} [Group G] [Finite G]

/-- **Isaacs' version of Artin's theorem** (virtual-character form): every rational-valued virtual
character of a finite group $G$ equals $\sum_{H \text{ cyclic}} \frac{a_H}{|N_G(H):H|} (1_H)^G$
for some integers $a_H \in \mathbb{Z}$. -/
theorem isaacs_artin_theorem_virtual {χ : ClassFunction ℂ G}
    (hχ : (χ : G → ℂ) ∈ virtualCharacters ℂ G) (hrat : IsRationalValued χ.1) :
    ∃ a : Subgroup G → ℤ,
      (∀ H : Subgroup G, ¬ IsCyclic H → a H = 0) ∧
      χ = ∑ᶠ (H : Subgroup G) (_ : IsCyclic H),
        ((a H : ℂ) / (H.relIndex (Subgroup.normalizer (H : Set G)) : ℂ)) • indTrivial H := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  obtain ⟨m, hm⟩ := exists_int_comb_conjZPowersIndicator hχ hrat
  choose rep hrep_cyc hrep_eq using exists_rep_cyclicOrbitType (G := G)
  have hind_o (o : CyclicOrbitType G) :
      conjZPowersIndicator o =
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ K ≤ rep o),
          (((μ (K.relIndex (rep o)) *
              ((Subgroup.normalizer (rep o : Set G)).relIndex
                (Subgroup.normalizer (K : Set G)) : ℤ) : ℤ) : ℂ) /
            (K.relIndex (Subgroup.normalizer (K : Set G)) : ℂ)) • indTrivial K := by
    have hnorm := natCard_normalizer_nsmul_conjZPowersIndicator (rep o) (hrep_cyc o)
    rw [hrep_eq o, finsum_cond_eq_sum_of_cond_iff
      (f := fun K : Subgroup G ↦ (μ (K.relIndex (rep o)) * (Nat.card K : ℤ)) • indTrivial K)
      (p := fun K : Subgroup G ↦ K ≤ rep o)
      (t := Finset.univ.filter (fun K : Subgroup G ↦ K ≤ rep o))
      (by simp)] at hnorm
    have hN_pos : (Nat.card (Subgroup.normalizer (rep o : Set G)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hdiv : conjZPowersIndicator o =
        (Nat.card (Subgroup.normalizer (rep o : Set G)) : ℂ)⁻¹ •
          ∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ K ≤ rep o),
            (μ (K.relIndex (rep o)) * (Nat.card K : ℤ)) • indTrivial K := by
      rw [← hnorm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN_pos, one_smul]
    rw [hdiv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    have hNle : Subgroup.normalizer (rep o : Set G) ≤ Subgroup.normalizer (K : Set G) :=
      normalizer_le_normalizer_of_le_of_isCyclic hK (hrep_cyc o)
    have hKle : K ≤ Subgroup.normalizer (K : Set G) := Subgroup.le_normalizer
    have hNK_pos : (Nat.card (Subgroup.normalizer (K : Set G)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hrel_K : K.relIndex (Subgroup.normalizer (K : Set G)) * Nat.card K =
        Nat.card (Subgroup.normalizer (K : Set G)) := by
      have hid := Subgroup.index_mul_card (K.subgroupOf (Subgroup.normalizer (K : Set G)))
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKle).toEquiv] at hid
    have hrel_N : (Subgroup.normalizer (rep o : Set G)).relIndex
          (Subgroup.normalizer (K : Set G)) *
        Nat.card (Subgroup.normalizer (rep o : Set G)) =
        Nat.card (Subgroup.normalizer (K : Set G)) := by
      have hid := Subgroup.index_mul_card
        ((Subgroup.normalizer (rep o : Set G)).subgroupOf (Subgroup.normalizer (K : Set G)))
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNle).toEquiv] at hid
    have hrel_K_ne : (K.relIndex (Subgroup.normalizer (K : Set G)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (relIndex_normalizer_pos K).ne'
    have hratio : (Nat.card (Subgroup.normalizer (rep o : Set G)) : ℂ)⁻¹ *
        (Nat.card K : ℂ) =
        ((Subgroup.normalizer (rep o : Set G)).relIndex
          (Subgroup.normalizer (K : Set G)) : ℂ) /
          (K.relIndex (Subgroup.normalizer (K : Set G)) : ℂ) := by
      rw [eq_div_iff hrel_K_ne]
      have h1 : (Nat.card (Subgroup.normalizer (rep o : Set G)) : ℂ)⁻¹ * (Nat.card K : ℂ) *
          (K.relIndex (Subgroup.normalizer (K : Set G)) : ℂ) =
          (Nat.card (Subgroup.normalizer (rep o : Set G)) : ℂ)⁻¹ *
            (Nat.card (Subgroup.normalizer (K : Set G)) : ℂ) := by
        rw [mul_assoc, ← Nat.cast_mul, mul_comm (Nat.card K), hrel_K]
      have h2 : ((Subgroup.normalizer (rep o : Set G)).relIndex
          (Subgroup.normalizer (K : Set G)) : ℂ) =
          (Nat.card (Subgroup.normalizer (K : Set G)) : ℂ) *
            (Nat.card (Subgroup.normalizer (rep o : Set G)) : ℂ)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hN_pos, ← Nat.cast_mul, hrel_N]
      rw [h1, h2, mul_comm]
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, Int.cast_mul, Int.cast_natCast, mul_left_comm,
      hratio]
    push_cast
    ring_nf
  let a : Subgroup G → ℤ := fun K ↦
    if IsCyclic K then
      ∑ o : CyclicOrbitType G,
        if K ≤ rep o then
          m o * μ (K.relIndex (rep o)) *
            ((Subgroup.normalizer (rep o : Set G)).relIndex (Subgroup.normalizer (K : Set G)) : ℤ)
        else 0
    else 0
  refine ⟨a, fun H hH ↦ by simp [a, hH], ?_⟩
  rw [finsum_cond_eq_sum_of_cond_iff
    (f := fun H : Subgroup G ↦
      ((a H : ℂ) / (H.relIndex (Subgroup.normalizer (H : Set G)) : ℂ)) • indTrivial H)
    (p := fun H : Subgroup G ↦ IsCyclic H)
    (t := Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H))
    (by simp)]
  rw [hm]
  simp_rw [hind_o, Finset.smul_sum]
  have hstep : (∑ o : CyclicOrbitType G,
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ K ≤ rep o),
        (m o : ℂ) • ((((μ (K.relIndex (rep o)) *
            ((Subgroup.normalizer (rep o : Set G)).relIndex
              (Subgroup.normalizer (K : Set G)) : ℤ)) : ℤ) : ℂ) /
          (K.relIndex (Subgroup.normalizer (K : Set G)) : ℂ)) • indTrivial K) =
      ∑ o : CyclicOrbitType G, ∑ K ∈ Finset.univ.filter (fun K : Subgroup G ↦ IsCyclic K),
        if K ≤ rep o then
          (((m o * μ (K.relIndex (rep o)) *
            ((Subgroup.normalizer (rep o : Set G)).relIndex
              (Subgroup.normalizer (K : Set G)) : ℤ) : ℤ) : ℂ) /
            (K.relIndex (Subgroup.normalizer (K : Set G)) : ℂ)) • indTrivial K
        else 0 := by
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun K _ ↦ ?_
    · ext K
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hK ↦ ⟨Subgroup.isCyclic_of_le hK, hK⟩, fun ⟨_, hK⟩ ↦ hK⟩
    · rw [smul_smul]
      congr 1
      push_cast
      ring
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKcyc : IsCyclic K := by simpa using hK
  simp only [a, hKcyc, ↓reduceIte]
  push_cast
  simp_rw [Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  split_ifs <;> simp

/-- **Isaacs' version of Artin's theorem**: every rational-valued character $\chi$ of a finite
group $G$ equals $\sum_{H \text{ cyclic}} \frac{a_H}{|N_G(H):H|} (1_H)^G$ for some integers
$a_H \in \mathbb{Z}$. -/
theorem isaacs_artin_theorem {χ : ClassFunction ℂ G}
    (hχ : IsCharacter χ) (hrat : IsRationalValued χ.1) :
    ∃ a : Subgroup G → ℤ,
      (∀ H : Subgroup G, ¬ IsCyclic H → a H = 0) ∧
      χ = ∑ᶠ (H : Subgroup G) (_ : IsCyclic H),
        ((a H : ℂ) / (H.relIndex (Subgroup.normalizer (H : Set G)) : ℂ)) • indTrivial H :=
  isaacs_artin_theorem_virtual hχ.mem_virtualCharacters hrat

end IsaacsArtin

section SerreArtin

variable {G : Type*} [Group G] [Finite G]

private lemma isCharacter_comap_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂] [Finite H₁]
    [Finite H₂] (e : H₁ ≃* H₂) {ψ : ClassFunction ℂ H₁} (hψ : IsCharacter ψ) :
    IsCharacter (ClassFunction.comap e.symm.toMonoidHom ψ) := by
  obtain ⟨V, hV, hVeq⟩ := isCharacter_iff_exists_fdRep.mp hψ
  let W : FDRep ℂ H₂ := FDRep.of (V.ρ.comp e.symm.toMonoidHom)
  have hW : 0 < Module.finrank ℂ W := by simpa [W] using hV
  have hchar := isCharacter_of_fdRep hW
  have hWeq : ClassFunction.ofFDRep W = ClassFunction.comap e.symm.toMonoidHom ψ := by
    ext x
    rw [ClassFunction.ofFDRep_apply, ClassFunction.comap_apply, ← hVeq,
      ClassFunction.ofFDRep_apply]
    rfl
  rwa [hWeq] at hchar

private lemma indClassFunction_conj_equivSMul (C : Subgroup G) (x : G) (f : ClassFunction ℂ C) :
    (MulAut.conj x • C).indClassFunction
        (ClassFunction.comap (Subgroup.equivSMul (MulAut.conj x) C).symm.toMonoidHom f) =
      C.indClassFunction f := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let C' := MulAut.conj x • C
  let e : C ≃* C' := Subgroup.equivSMul (MulAut.conj x) C
  let f' : ClassFunction ℂ C' := ClassFunction.comap e.symm.toMonoidHom f
  have hcard_eq : Nat.card C' = Nat.card C :=
    (Subgroup.IsConjugate.card_eq ⟨x, rfl⟩).symm
  have hpos : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  ext g
  apply mul_left_cancel₀ hpos
  have h1 := Subgroup.natCard_nsmul_indClassFun C' (ClassFunction.mem_iff.mp f'.2) g
  have h2 := Subgroup.natCard_nsmul_indClassFun C (ClassFunction.mem_iff.mp f.2) g
  have hcoe1 : (C'.indClassFunction f').1 g = Subgroup.indClassFun C' f'.1 g :=
    Subgroup.indClassFunction_apply C' f' g
  have hcoe2 : (C.indClassFunction f).1 g = Subgroup.indClassFun C f.1 g :=
    Subgroup.indClassFunction_apply C f g
  rw [hcoe1, hcoe2]
  have hns1 : (Nat.card C : ℂ) * Subgroup.indClassFun C' f'.1 g =
      Nat.card C' • Subgroup.indClassFun C' f'.1 g := by
    rw [hcard_eq, ← smul_eq_mul, Nat.cast_smul_eq_nsmul]
  have hns2 : (Nat.card C : ℂ) * Subgroup.indClassFun C f.1 g =
      Nat.card C • Subgroup.indClassFun C f.1 g := by
    rw [← smul_eq_mul, Nat.cast_smul_eq_nsmul]
  rw [hns1, hns2, h1, h2]
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun y ↦ ?_
  dsimp only [Equiv.coe_mulRight]
  have hconj : (y * x)⁻¹ * g * (y * x) = x⁻¹ * (y⁻¹ * g * y) * x := by group
  have hmem_iff : y⁻¹ * g * y ∈ C' ↔ (y * x)⁻¹ * g * (y * x) ∈ C := by
    rw [hconj, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : (MulAut.conj x)⁻¹ • (y⁻¹ * g * y) = x⁻¹ * (y⁻¹ * g * y) * x := by
      simp [MulAut.smul_def, mul_assoc]
    rw [hinv]
  by_cases hy : (y * x)⁻¹ * g * (y * x) ∈ C
  · have hy' : y⁻¹ * g * y ∈ C' := hmem_iff.mpr hy
    rw [dite_eq_left hy', dite_eq_left hy]
    dsimp only [f']
    rw [ClassFunction.comap_apply]
    change f.1 (e.symm ⟨y⁻¹ * g * y, hy'⟩) = f.1 ⟨(y * x)⁻¹ * g * (y * x), hy⟩
    have heval : e.symm ⟨y⁻¹ * g * y, hy'⟩ = ⟨(y * x)⁻¹ * g * (y * x), hy⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      change y⁻¹ * g * y = x * ((y * x)⁻¹ * g * (y * x)) * x⁻¹
      rw [hconj]
      group
    rw [heval]
  · have hy' : y⁻¹ * g * y ∉ C' := fun h ↦ hy (hmem_iff.mp h)
    rw [dite_eq_right hy', dite_eq_right hy]

private lemma indClassFunction_subgroupOf {K H : Subgroup G} (hKH : K ≤ H)
    (f : ClassFunction ℂ K) :
    H.indClassFunction ((K.subgroupOf H).indClassFunction
        (ClassFunction.comap (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom f)) =
      K.indClassFunction f := by
  ext g
  have h := Subgroup.indClassFun_indClassFun_subgroupOf K hKH (ClassFunction.mem_iff.mp f.2)
  have hg := congrFun h g
  rw [Subgroup.indClassFunction_apply, Subgroup.indClassFunction_apply]
  refine Eq.trans ?_ hg
  congr 2
  funext x
  rw [Subgroup.indClassFunction_apply]
  congr 2
  funext y
  exact ClassFunction.comap_apply _ _ _

/-- **Serre's version of Artin's theorem**: for subgroups $H_1, \dots, H_n \le G$ of a finite
group $G$, every element of $G$ is conjugate to an element in one of the $H_i$ if and only if every
character of $G$ is a $\mathbb{Q}$-linear combination of characters induced from the $H_i$. -/
theorem serre_artin_theorem {n : ℕ} (H : Fin n → Subgroup G) :
    (∀ g : G, ∃ i : Fin n, ∃ x : G, x * g * x⁻¹ ∈ H i) ↔
      ∀ χ : ClassFunction ℂ G, IsCharacter χ →
        ∃ (m : ℕ) (idx : Fin m → Fin n) (ψ : ∀ j, ClassFunction ℂ (H (idx j)))
          (c : Fin m → ℚ),
          (∀ j, IsCharacter (ψ j)) ∧
            χ = ∑ j, (c j : ℂ) • (H (idx j)).indClassFunction (ψ j) := by
  constructor
  · intro hcov χ hχ
    have hmem : (Nat.card G • (χ : G → ℂ)) ∈
        TauCeti.ClassFunction.indCharacterSpanInt ℂ G (fun C ↦ IsCyclic C) :=
      TauCeti.ClassFunction.natCard_nsmul_mem_indCharacterSpanInt_isCyclic hχ.mem_virtualCharacters
    let S : AddSubgroup (G → ℂ) :=
      { carrier := {f : G → ℂ | ∃ (l : List (Σ i : Fin n, ClassFunction ℂ (H i) × ℚ)),
          (∀ p ∈ l, IsCharacter p.2.1) ∧
            f = (l.map (fun p ↦ (p.2.2 : ℂ) • (H p.1).indClassFunction p.2.1)).sum.1}
        zero_mem' := ⟨[], by simp, by simp⟩
        add_mem' := by
          rintro f₁ f₂ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
          refine ⟨l₁ ++ l₂, fun p hp ↦ ?_, ?_⟩
          · rcases List.mem_append.mp hp with h1 | h2
            · exact hl₁ p h1
            · exact hl₂ p h2
          · simp [List.map_append, List.sum_append]
        neg_mem' := by
          rintro f ⟨l, hl, rfl⟩
          let negElem : (Σ i : Fin n, ClassFunction ℂ (H i) × ℚ) →
              (Σ i : Fin n, ClassFunction ℂ (H i) × ℚ) := fun p ↦ ⟨p.1, p.2.1, -p.2.2⟩
          refine ⟨l.map negElem, fun p hp ↦ ?_, ?_⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact hl q hq
          · have hneg : -(l.map (fun p ↦ (p.2.2 : ℂ) • (H p.1).indClassFunction p.2.1)).sum =
                ((l.map negElem).map
                  (fun p ↦ (p.2.2 : ℂ) • (H p.1).indClassFunction p.2.1)).sum := by
              clear hl
              induction l with
              | nil => simp
              | cons a t ih =>
                simp only [List.map_cons, List.sum_cons, neg_add_rev, Rat.cast_neg, neg_smul,
                  add_comm, negElem] at ih ⊢
                rw [ih]
            exact congrArg Subtype.val hneg }
    have hle : TauCeti.ClassFunction.indCharacterSpanInt ℂ G (fun C ↦ IsCyclic C) ≤ S := by
      rw [TauCeti.ClassFunction.indCharacterSpanInt_le_iff]
      intro C hC d ρ hρ
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hC
      obtain ⟨i, x, hx⟩ := hcov (g : G)
      let C' : Subgroup G := MulAut.conj x • C
      have hC'H : C' ≤ H i := by
        intro z hz
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hz
        have hinv : (MulAut.conj x)⁻¹ • z = x⁻¹ * z * x := by simp [MulAut.smul_def]
        rw [hinv] at hz
        let w : C := ⟨x⁻¹ * z * x, hz⟩
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top w)
        have hwk : (w : G) = (g : G) ^ k := (congrArg Subtype.val hk).symm
        have hz_eq : z = (x * (g : G) * x⁻¹) ^ k := by
          have hmul : (x * (g : G) * x⁻¹) ^ k = x * (g : G) ^ k * x⁻¹ := by
            rw [← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
          rw [hmul, ← hwk]
          have hzx : x * (w : G) * x⁻¹ = z := by dsimp [w]; group
          exact hzx.symm
        rw [hz_eq]
        exact (H i).zpow_mem hx k
      have hd_pos : 0 < d := by
        have hne : d ≠ 0 := by
          intro hd0
          subst hd0
          let _ := hρ
          have hnt : Nontrivial (Fin 0 → ℂ) := hρ.nontrivial
          exact not_nontrivial (Fin 0 → ℂ) hnt
        exact Nat.pos_of_ne_zero hne
      have hcharρ : IsCharacter (TauCeti.ClassFunction.ofCharacter ρ) := by
        have hfd : ClassFunction.ofCharacter ρ = ClassFunction.ofFDRep (FDRep.of ρ) :=
          (ClassFunction.ofFDRep_eq_ofCharacter (FDRep.of ρ)).symm
        rw [hfd]
        exact isCharacter_of_fdRep (by simpa using hd_pos)
      let f₁ : ClassFunction ℂ C' :=
        ClassFunction.comap (Subgroup.equivSMul (MulAut.conj x) C).symm.toMonoidHom
          (ClassFunction.ofCharacter ρ)
      have hf₁ : IsCharacter f₁ := isCharacter_comap_mulEquiv _ hcharρ
      let f₂ : ClassFunction ℂ (C'.subgroupOf (H i)) :=
        ClassFunction.comap (Subgroup.subgroupOfEquivOfLe hC'H).toMonoidHom f₁
      have hf₂ : IsCharacter f₂ :=
        isCharacter_comap_mulEquiv (Subgroup.subgroupOfEquivOfLe hC'H).symm hf₁
      let ψ₀ : ClassFunction ℂ (H i) := (C'.subgroupOf (H i)).indClassFunction f₂
      have hψ₀ : IsCharacter ψ₀ := hf₂.indClassFunction
      have hind_eq : (H i).indClassFunction ψ₀ =
          C.indClassFunction (ClassFunction.ofCharacter ρ) := by
        rw [indClassFunction_subgroupOf hC'H f₁, indClassFunction_conj_equivSMul]
      refine ⟨[⟨i, ψ₀, 1⟩], fun p hp ↦ ?_, ?_⟩
      · simp only [List.mem_singleton] at hp
        subst hp
        exact hψ₀
      · simp [hind_eq]
    obtain ⟨l, hl, hsum⟩ := hle hmem
    let idx : Fin l.length → Fin n := fun j ↦ (l.get j).1
    let ψ : ∀ j, ClassFunction ℂ (H (idx j)) := fun j ↦ (l.get j).2.1
    let c : Fin l.length → ℚ := fun j ↦ (l.get j).2.2 / (Nat.card G : ℚ)
    refine ⟨l.length, idx, ψ, c, fun j ↦ hl _ (List.get_mem l j), ?_⟩
    have hG_pos : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hlist_eq : ∀ (l' : List (Σ i : Fin n, ClassFunction ℂ (H i) × ℚ)),
        (l'.map (fun p ↦ (p.2.2 : ℂ) • (H p.1).indClassFunction p.2.1)).sum =
          ∑ j : Fin l'.length,
            ((l'.get j).2.2 : ℂ) • (H (l'.get j).1).indClassFunction (l'.get j).2.1 := by
      intro l'
      induction l' with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
          List.get_cons_zero]
        rw [ih]
        rfl
    have hl_sum := hlist_eq l
    have hcf : (Nat.card G : ℂ) • χ =
        ∑ j : Fin l.length, ((l.get j).2.2 : ℂ) • (H (idx j)).indClassFunction (ψ j) := by
      apply Subtype.ext
      rw [SetLike.val_smul, Nat.cast_smul_eq_nsmul, ← hl_sum]
      exact hsum
    have hdiv := congrArg ((Nat.card G : ℂ)⁻¹ • ·) hcf
    rw [smul_smul, inv_mul_cancel₀ hG_pos, one_smul, Finset.smul_sum] at hdiv
    rw [hdiv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 1
    simp [c, Rat.cast_natCast, div_eq_inv_mul]
  · intro hchar g
    classical
    obtain ⟨m, idx, ψ, c, -, hsum⟩ :=
      hchar (trivialClassFunction G) (trivialClassFunction_isCharacter (G := G))
    by_contra hnone
    push Not at hnone
    have hval := congrFun (congrArg Subtype.val hsum) g
    rw [trivialClassFunction_apply, Submodule.coe_sum, Finset.sum_apply] at hval
    have hzero : ∀ j : Fin m, ((c j : ℂ) • (H (idx j)).indClassFunction (ψ j)).1 g = 0 := by
      intro j
      let _ : Fintype (G ⧸ H (idx j)) := Fintype.ofFinite _
      rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Subgroup.indClassFunction_apply,
        Subgroup.indClassFun_apply]
      have hsum_zero : (∑ t : G ⧸ H (idx j),
          if h : (Quotient.out t)⁻¹ * g * Quotient.out t ∈ H (idx j) then
            (ψ j).1 ⟨(Quotient.out t)⁻¹ * g * Quotient.out t, h⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [dite_eq_right]
        intro ht
        have hht : (Quotient.out t)⁻¹ * g * (Quotient.out t)⁻¹⁻¹ ∈ H (idx j) := by
          simpa using ht
        exact absurd hht (hnone (idx j) (Quotient.out t)⁻¹)
      rw [hsum_zero, mul_zero]
    simp_rw [hzero, Finset.sum_const_zero] at hval
    exact one_ne_zero hval

end SerreArtin

end Papers.arxiv_2601_12185
