module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.CyclicMaximal
public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2610_27846.Preliminaries

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Positivity
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.Index.Two
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Groups Containing a Cyclic Subgroup of Index $2$ (`arXiv:2610.27846`)

Section 5 of Pálfy--Simonyi (`arXiv:2610.27846`): $G = M \rtimes H$,
Equations `(3)`--`(4)`, Table 3, and uniqueness.

## Main declarations
* `Papers.arxiv_2610_27846.centralizer_sylow_eq_of_isCyclic_index_eq_two`,
  `Papers.arxiv_2610_27846.exists_normal_isCyclic_odd_complement_of_index_eq_two`,
  `Papers.arxiv_2610_27846.elementOrderSum_subgroupOf_le_sylow_two`,
  `Papers.arxiv_2610_27846.eq_index2a`, `Papers.arxiv_2610_27846.eq_index2b`,
  `Papers.arxiv_2610_27846.index_two_table3_cases`,
  `Papers.arxiv_2610_27846.index_two_sylow_types_pairwise_nonisomorphic`,
  `Papers.arxiv_2610_27846.index_two_unique_up_to_mulEquiv`

## Source correspondence & Source discrepancies
`Largesum.tex` (`arXiv:2610.27846`), lines 400--450.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_27846
open Multiplicative (toAdd ofAdd)
open SemidirectProduct (rightHom mul_left mul_right equivProd lift)

section StructuralDecomposition

section
variable {G : Type*} [Group G] [Finite G]
private lemma one_le_fact2 {C : Subgroup G} (hC : C.index = 2) :
    1 ≤ (Nat.card G).factorization 2 :=
  Nat.Prime.factorization_pos_of_dvd Nat.prime_two Nat.card_pos.ne' (hC ▸ C.index_dvd_card)
private lemma odd_ordCompl2 : Odd (ordCompl[2] (Nat.card G)) :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two Nat.card_pos.ne'))
omit [Group G] [Finite G] in
private lemma card_eq_two_pow_mul_ordCompl :
    Nat.card G = 2 ^ (Nat.card G).factorization 2 * ordCompl[2] (Nat.card G) :=
  (Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) 2).symm
private lemma card_C_eq {C : Subgroup G} (hC : C.index = 2) :
    Nat.card C = 2 ^ ((Nat.card G).factorization 2 - 1) * ordCompl[2] (Nat.card G) := by
  have h1 := Subgroup.card_mul_index C; rw [hC] at h1
  conv at h1 => rhs; rw [card_eq_two_pow_mul_ordCompl]
  have h2 : 2 ^ (Nat.card G).factorization 2 = 2 ^ ((Nat.card G).factorization 2 - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (one_le_fact2 hC)]
  exact Nat.mul_right_cancel two_pos <| by rw [h1]; nth_rw 1 [h2]; ring
private lemma coprime_ordCompl_two_pow (k : ℕ) : (ordCompl[2] (Nat.card G)).Coprime (2 ^ k) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Nat.prime_two Nat.card_pos.ne')).symm.pow_right k
private lemma sylow_two_card (H : Sylow 2 G) : Nat.card H = 2 ^ (Nat.card G).factorization 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; H.card_eq_multiplicity
private lemma card_map {A B : Type*} [Group A] [Group B] (S : Subgroup A) (f : A →* B)
    (hf : Function.Injective f) : Nat.card (S.map f) = Nat.card S :=
  Nat.card_congr (Subgroup.equivMapOfInjective S f hf).symm.toEquiv
private lemma exists_gen_ord {H : Type*} [Group H] (S : Subgroup H) [IsCyclic S] [Finite S] :
    ∃ g : S, orderOf (g : H) = Nat.card S ∧ Subgroup.zpowers (g : H) = S := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic S›
  have ho := (Subgroup.orderOf_coe g).trans (orderOf_eq_card_of_zpowers_eq_top hg)
  exact ⟨g, ho, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 g.2)
    (by rw [Nat.card_zpowers, ho])⟩
private lemma exists_notMem_of_card_lt {H : Type*} [Group H] {K : Subgroup H}
    (hlt : Nat.card K < Nat.card H) : ∃ x : H, x ∉ K := by
  by_contra h; push Not at h
  rw [show K = ⊤ from eq_top_iff.mpr fun x _ ↦ h x, Subgroup.card_top] at hlt; omega
omit [Finite G] in
private lemma commute_of_mem_isCyclic {C : Subgroup G} [IsCyclic C] {a b : G}
    (ha : a ∈ C) (hb : b ∈ C) : Commute a b :=
  let _ : CommGroup C := ‹IsCyclic C›.commGroup
  congrArg Subtype.val (mul_comm (⟨a, ha⟩ : C) ⟨b, hb⟩)
private noncomputable def oddBase {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) : Subgroup G :=
  (Classical.choose (exists_subgroup_card_eq_of_isCyclic (C := C)
    (d := ordCompl[2] (Nat.card G)) (by rw [card_C_eq hC]; exact dvd_mul_left _ _))).map C.subtype
private lemma oddBase_le {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) : oddBase hC ≤ C :=
  Subgroup.map_subtype_le _
private lemma oddBase_card {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) :
    Nat.card (oddBase hC) = ordCompl[2] (Nat.card G) := by
  dsimp only [oddBase]; rw [card_map _ _ C.subtype_injective]
  exact Classical.choose_spec (exists_subgroup_card_eq_of_isCyclic (C := C)
    (by rw [card_C_eq hC]; exact dvd_mul_left _ _))
private lemma oddBase_isCyclic {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) :
    IsCyclic (oddBase hC) :=
  isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe (oddBase_le hC)).surjective
private lemma eq_of_le_isCyclic_card_eq {C A B : Subgroup G} [IsCyclic C] (hA : A ≤ C)
    (hB : B ≤ C) (hcard : Nat.card A = Nat.card B) : A = B := by
  have hm := congrArg (Subgroup.map C.subtype) (by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB).toEquiv, hcard] :
      A.subgroupOf C = B.subgroupOf C)
  rwa [Subgroup.map_subgroupOf_eq_of_le hA, Subgroup.map_subgroupOf_eq_of_le hB] at hm
private lemma normal_of_le_isCyclic_normal {C A : Subgroup G} [IsCyclic C] (hCN : C.Normal)
    (hA : A ≤ C) : A.Normal := ⟨fun x hx g ↦
  (eq_of_le_isCyclic_card_eq (by rintro _ ⟨y, hy, rfl⟩; exact hCN.conj_mem y (hA hy) g) hA
    (card_map A (MulAut.conj g).toMonoidHom (MulAut.conj g).injective)) ▸ ⟨x, hx, rfl⟩⟩
private lemma oddBase_isComplement' {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) : (oddBase hC).IsComplement' (H : Subgroup G) :=
  Subgroup.isComplement'_of_coprime
    (by rw [oddBase_card hC, sylow_two_card H, mul_comm, ← card_eq_two_pow_mul_ordCompl])
    (by rw [oddBase_card hC, sylow_two_card H]; exact coprime_ordCompl_two_pow _)
private lemma not_sylow_two_le {C : Subgroup G} (hC : C.index = 2) (H : Sylow 2 G) :
    ¬ (H : Subgroup G) ≤ C := fun hle ↦ by
  have hd := Subgroup.card_dvd_of_le hle; rw [sylow_two_card H, card_C_eq hC] at hd
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((coprime_ordCompl_two_pow _).symm.dvd_of_dvd_mul_right hd); have := one_le_fact2 hC; omega
private lemma subgroupOf_sylow_two_props {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) : let K := C.subgroupOf (H : Subgroup G)
    IsCyclic K ∧ K.index = 2 ∧ Nat.card K = 2 ^ ((Nat.card G).factorization 2 - 1) := by
  intro K; have : C.Normal := Subgroup.normal_of_index_eq_two hC
  let φ : H →* G ⧸ C := (QuotientGroup.mk' C).comp (H : Subgroup G).subtype
  have hdvd : K.index ∣ 2 := by
    have eR := (QuotientGroup.quotientMulEquivOfEq
      (by ext h; exact (QuotientGroup.eq_one_iff (h : G)).symm : K = φ.ker)).trans
        (QuotientGroup.quotientKerEquivRange φ)
    rw [Subgroup.index_eq_card, Nat.card_congr eR.toEquiv]
    simpa only [← Subgroup.index_eq_card, hC] using Subgroup.card_subgroup_dvd_card φ.range
  have hKidx : K.index = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left fun h1 ↦
    not_sylow_two_le hC H fun x hx ↦
      (Subgroup.index_eq_one.mp h1 ▸ Subgroup.mem_top (⟨x, hx⟩ : H) : (⟨x, hx⟩ : H) ∈ K)
  have hmul := (Subgroup.card_mul_index K).trans (sylow_two_card H)
  rw [hKidx, show 2 ^ (Nat.card G).factorization 2 = 2 ^ ((Nat.card G).factorization 2 - 1) * 2
    by rw [← pow_succ, Nat.sub_add_cancel (one_le_fact2 hC)]] at hmul
  let eK := (Subgroup.subgroupOfEquivOfLe (fun _ ⟨_, hx, h⟩ ↦ h ▸ hx :
    K.map (H : Subgroup G).subtype ≤ C)).trans (Subgroup.equivMapOfInjective K
      (H : Subgroup G).subtype (H : Subgroup G).subtype_injective).symm
  exact ⟨isCyclic_of_surjective eK eK.surjective, hKidx, by omega⟩
end

/-- If $G$ is a finite group with `NoCyclicSylowInCenter G` and a cyclic subgroup $C$ of index $2$,
then for every odd prime $p \mid |G|$ and Sylow $p$-subgroup $P$, we have $P \le C$, $P \unlhd G$,
$P$ is cyclic, and $C_G(P) = C$ (`Largesum.tex:402`). -/
theorem centralizer_sylow_eq_of_isCyclic_index_eq_two {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ Nat.card G) (P : Sylow p G) :
    (P : Subgroup G) ≤ C ∧ (P : Subgroup G).Normal ∧ IsCyclic P ∧
      Subgroup.centralizer ((P : Subgroup G) : Set G) = C := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_subgroup_card_eq_of_isCyclic (C := C) ((((Nat.coprime_primes hp
    Nat.prime_two).mpr hp2).pow_left _).dvd_of_dvd_mul_right (by
      rw [← hC, Subgroup.card_mul_index]; exact Nat.ordProj_dvd _ _))
  let Q₁ : Subgroup G := Q₀.map C.subtype
  have hQ₁_card : Nat.card Q₁ = p ^ (Nat.card G).factorization p := by
    rw [card_map _ _ C.subtype_injective, hQ₀]
  have hQ₁_norm := normal_of_le_isCyclic_normal (Subgroup.normal_of_index_eq_two hC)
    (Subgroup.map_subtype_le _ : Q₁ ≤ C)
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card hQ₁_card).exists_le_sylow
  have hQ₁_eq : (Q : Subgroup G) = Q₁ :=
    (Subgroup.eq_of_le_of_card_ge hQ (by rw [Q.card_eq_multiplicity, hQ₁_card])).symm
  have : Unique (Sylow p G) := Sylow.unique_of_normal Q (hQ₁_eq ▸ hQ₁_norm)
  obtain rfl : P = Q := Subsingleton.elim P Q
  have hPle : (P : Subgroup G) ≤ C := hQ₁_eq ▸ Subgroup.map_subtype_le _
  have hPcyc : IsCyclic P :=
    isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hPle).surjective
  have hcent_lt : Subgroup.centralizer ((P : Subgroup G) : Set G) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ (noCyclicSylowInCenter_iff G).mp hZ p hp hdvd P hPcyc
      fun x hx ↦ Subgroup.mem_center_iff.mpr fun g ↦
        (Subgroup.mem_centralizer_iff.mp (htop ▸ Subgroup.mem_top g) x hx).symm
  have hC_le : C ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) :=
    fun c hc x hx ↦ (commute_of_mem_isCyclic (hPle hx) hc).eq
  refine ⟨hPle, hQ₁_eq ▸ hQ₁_norm, hPcyc, ?_⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp (hC ▸ Subgroup.index_dvd_of_le hC_le) with h1 | h2
  · exact absurd (Subgroup.index_eq_one.mp h1) hcent_lt.ne
  · have h1 := (Subgroup.centralizer ((P : Subgroup G) : Set G)).card_mul_index
    have h2' := C.card_mul_index; rw [h2] at h1; rw [hC] at h2'
    exact (Subgroup.eq_of_le_of_card_ge hC_le (by omega)).symm

private lemma conj_oddBase_eq_inv {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    {h : G} (hhC : h ∉ C) : ∀ x ∈ oddBase hC, h * x * h⁻¹ = x⁻¹ := by
  have : IsCyclic (oddBase hC) := oddBase_isCyclic hC
  have hMnorm := normal_of_le_isCyclic_normal (Subgroup.normal_of_index_eq_two hC) (oddBase_le hC)
  obtain ⟨x₀, hx₀_ord, hx₀_zpow⟩ := exists_gen_ord (oddBase hC)
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp
    (by rw [hx₀_zpow]; exact hMnorm.conj_mem _ x₀.2 h)
  have hconj_pow : ∀ y ∈ oddBase hC, h * y * h⁻¹ = y ^ r := fun y hy ↦ by
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (by rwa [hx₀_zpow])
    rw [← hs, ← MulAut.conj_apply h ((x₀ : G) ^ s), map_zpow, MulAut.conj_apply, ← hr,
      ← zpow_mul, mul_comm r s, zpow_mul]
  have hh2_mem : h ^ 2 ∈ C := (Subgroup.indexTwoCharacter_eq_one_iff hC).mp
    (by rw [map_pow]; exact (by decide : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1) _)
  have hdvd_all : ∀ p ∈ (Nat.card (oddBase hC)).primeFactors,
      ((p ^ (Nat.card (oddBase hC)).factorization p : ℕ) : ℤ) ∣ r + 1 := fun p hpM ↦ by
    have hp := Nat.prime_of_mem_primeFactors hpM; have hp_dvd := Nat.dvd_of_mem_primeFactors hpM
    have hp2 : p ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr odd_ordCompl2)
      (even_iff_two_dvd.mpr (h2 ▸ oddBase_card hC ▸ hp_dvd))
    have : Fact p.Prime := ⟨hp⟩; let P : Sylow p G := default
    obtain ⟨hPle, _, _, hcent⟩ := centralizer_sylow_eq_of_isCyclic_index_eq_two hZ hC hp hp2
      (dvd_trans hp_dvd (oddBase_card hC ▸ Nat.ordCompl_dvd _ _)) P
    set k := (Nat.card (oddBase hC)).factorization p
    have hPk_eq : Nat.card P = p ^ k := by
      rw [P.card_eq_multiplicity]; change _ = p ^ (Nat.card (oddBase hC)).factorization p
      rw [oddBase_card hC, Nat.factorization_ordCompl, Finsupp.erase_ne hp2]
    obtain ⟨R, hR⟩ := exists_subgroup_card_eq_of_isCyclic (C := oddBase hC)
      (Nat.ordProj_dvd (Nat.card (oddBase hC)) p)
    have hP_le : (P : Subgroup G) ≤ oddBase hC := (eq_of_le_isCyclic_card_eq hPle
      ((Subgroup.map_subtype_le _).trans (oddBase_le hC))
      (by rw [card_map _ _ (oddBase hC).subtype_injective, hR, hPk_eq])) ▸
      Subgroup.map_subtype_le _
    obtain ⟨gP, hgP_ord', hgP_zpow⟩ := exists_gen_ord (P : Subgroup G)
    have hgP_ord : orderOf (gP : G) = p ^ k := hgP_ord'.trans hPk_eq
    have hgP_conj := hconj_pow _ (hP_le gP.2)
    have hsq : (gP : G) ^ (r ^ 2) = (gP : G) := by
      have hc2 := (Subgroup.mem_centralizer_iff.mp (hcent ▸ hh2_mem) (gP : G) gP.2).symm
      have hhh : h * (h * (gP : G) * h⁻¹) * h⁻¹ = (gP : G) := by
        rw [show h * (h * (gP : G) * h⁻¹) * h⁻¹ = h ^ 2 * (gP : G) * (h ^ 2)⁻¹ by rw [sq]; group,
          hc2, mul_inv_cancel_right]
      rwa [hgP_conj, ← MulAut.conj_apply, map_zpow, MulAut.conj_apply, hgP_conj,
        ← zpow_mul, ← sq] at hhh
    have hdvd_sq : ((p ^ k : ℕ) : ℤ) ∣ (r - 1) * (r + 1) := by
      simpa [hgP_ord] using (orderOf_dvd_iff_zpow_eq_one (x := (gP : G))).mpr (by
        rw [show (r - 1) * (r + 1) = r ^ 2 - 1 by ring, zpow_sub_one, hsq, mul_inv_cancel])
    have hcop : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → IsCoprime ((p ^ k : ℕ) : ℤ) z := fun z hz ↦
      mod_cast (Int.isCoprime_iff_gcd_eq_one.mpr (((Nat.dvd_prime hp).mp (by
        exact_mod_cast Int.gcd_dvd_left (p : ℤ) z)).resolve_right fun hpeq ↦
          hz (hpeq ▸ Int.gcd_dvd_right (p : ℤ) z))).pow_left
    refine (hcop _ fun hpr ↦ hhC (hcent ▸ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_)
      ).dvd_of_dvd_mul_left hdvd_sq
    have hnot_add : ¬ (p : ℤ) ∣ r + 1 := fun hpa ↦ by
      have h2d : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := by
        simpa [show r + 1 - (r - 1) = 2 by ring] using dvd_sub hpa hpr
      rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2d) with h2 | h2
      exacts [hp.ne_one h2, hp2 h2]
    have hgr1 : (gP : G) ^ (r - 1) = 1 := orderOf_dvd_iff_zpow_eq_one.mp
      (hgP_ord ▸ (hcop _ hnot_add).dvd_of_dvd_mul_right hdvd_sq)
    have hcomm : Commute (gP : G) h := (mul_inv_eq_iff_eq_mul.mp (by
      rw [hgP_conj, show r = (r - 1) + 1 by ring, zpow_add_one, hgr1, one_mul])).symm
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hgP_zpow.symm ▸ hy)
    rw [← hz]; exact (hcomm.zpow_left z).eq
  have h1 : (x₀ : G) ^ (r + 1) = 1 := orderOf_dvd_iff_zpow_eq_one.mp <| hx₀_ord ▸ by
    rcases eq_or_ne (r + 1) 0 with hr0 | hr0; · simp [hr0]
    have hna0 := Int.natAbs_ne_zero.mpr hr0
    refine Int.ofNat_dvd_left.mpr <| (Nat.factorization_le_iff_dvd Nat.card_pos.ne' hna0).mp
      fun p ↦ if hpM : p ∈ (Nat.card (oddBase hC)).primeFactors then
        ((Nat.prime_of_mem_primeFactors hpM).pow_dvd_iff_le_factorization hna0).mp
          (Int.ofNat_dvd_left.mp (hdvd_all p hpM))
      else by rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]; omega
  intro x hx; obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hx₀_zpow.symm ▸ hx)
  rw [hconj_pow x hx, ← hz, ← zpow_mul, mul_comm z r, zpow_mul,
    show (x₀ : G) ^ r = (x₀ : G) ^ (r + 1) * (x₀ : G)⁻¹ by group, h1, one_mul, inv_zpow]

/-- Structural decomposition for a finite group $G$ with `NoCyclicSylowInCenter G` and a cyclic
subgroup $C$ of index $2$: for any Sylow $2$-subgroup $H$, there exists a normal cyclic odd-order
Hall subgroup $M \le C$ complementing $H$ such that $K = C \cap H$ is cyclic of index $2$ in $H$,
$K$ centralizes $M$, and $H \setminus K$ inverts $M$ (`Largesum.tex:400-405`). -/
theorem exists_normal_isCyclic_odd_complement_of_index_eq_two {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) :
    ∃ M : Subgroup G, M ≤ C ∧ M.Normal ∧ IsCyclic M ∧
      Nat.card M = ordCompl[2] (Nat.card G) ∧ M.IsComplement' (H : Subgroup G) ∧
      IsCyclic (C.subgroupOf (H : Subgroup G)) ∧ (C.subgroupOf (H : Subgroup G)).index = 2 ∧
      Nat.card (C.subgroupOf (H : Subgroup G)) = 2 ^ ((Nat.card G).factorization 2 - 1) ∧
      ∀ x ∈ M, ∀ h ∈ (H : Subgroup G),
        (h ∈ C → h * x * h⁻¹ = x) ∧ (h ∉ C → h * x * h⁻¹ = x⁻¹) := by
  obtain ⟨hKcyc, hKidx, hKcard⟩ := subgroupOf_sylow_two_props hC H
  exact ⟨oddBase hC, oddBase_le hC,
    normal_of_le_isCyclic_normal (Subgroup.normal_of_index_eq_two hC) (oddBase_le hC),
    oddBase_isCyclic hC, oddBase_card hC, oddBase_isComplement' hC H, hKcyc, hKidx, hKcard,
    fun x hx h _ ↦ ⟨fun hhC ↦ by
      rw [(commute_of_mem_isCyclic hhC (oddBase_le hC hx)).eq, mul_inv_cancel_right],
      fun hhC ↦ conj_oddBase_eq_inv hZ hC hhC x hx⟩⟩

end StructuralDecomposition

section OrderSumIdentities

/-- For any Sylow $2$-subgroup $H$ of $G$, $\psi(C \cap H) \le \psi(H)$. -/
theorem elementOrderSum_subgroupOf_le_sylow_two {G : Type*} [Group G] [Finite G]
    (C : Subgroup G) (H : Sylow 2 G) :
    Monoid.elementOrderSum (C.subgroupOf (H : Subgroup G)) ≤ Monoid.elementOrderSum H := by
  simpa [Monoid.elementOrderSum_congr (Subgroup.topEquiv (G := H))] using
    Monoid.elementOrderSum_subgroup_le (le_top : C.subgroupOf (H : Subgroup G) ≤ ⊤)

private lemma orderOf_oddBase_mul_of_not_mem {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    {u : G} (hu : u ∈ oddBase hC) {h : G} (hhC : h ∉ C) : orderOf (u * h) = orderOf h := by
  set m := ordCompl[2] (Nat.card G); let y : oddBase hC := ⟨u, hu⟩ ^ ((m + 1) / 2)
  have ⟨_, _⟩ := odd_ordCompl2 (G := G)
  have hy_sq : (y : G) * (y : G) = u := congrArg Subtype.val (show y * y = ⟨u, hu⟩ by
    dsimp only [y]; rw [← pow_add, show (m + 1) / 2 + (m + 1) / 2 = m + 1 by omega, pow_succ,
      show (⟨u, hu⟩ : oddBase hC) ^ m = 1 by simp [m, ← oddBase_card hC], one_mul])
  have hc := conj_oddBase_eq_inv hZ hC hhC (y : G)⁻¹ ((oddBase hC).inv_mem y.2); rw [inv_inv] at hc
  rw [show u * h = (y : G) * h * (y : G)⁻¹ by
    rw [show (y : G) * h * (y : G)⁻¹ = (y : G) * (h * (y : G)⁻¹ * h⁻¹) * h by group, hc, hy_sq]]
  exact (MulAut.conj (y : G)).orderOf_eq h

/-- **Equation `(3)`** (`\label{eq-index2a}`, `Largesum.tex:407`):
$\psi(G) = \psi(C) + m(\psi(H) - \psi(K)) = \psi(m)\psi(2^{a-1}) + m(\psi(H) - \psi(K))$. -/
theorem eq_index2a {G : Type*} [Group G] [Finite G] (hZ : NoCyclicSylowInCenter G)
    {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) (H : Sylow 2 G) :
    let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
    let K := C.subgroupOf (H : Subgroup G)
    Monoid.elementOrderSum G =
        Monoid.elementOrderSum C + m * (Monoid.elementOrderSum H - Monoid.elementOrderSum K) ∧
      Monoid.elementOrderSum G =
        Nat.cyclicElementOrderSum m * Nat.cyclicElementOrderSum (2 ^ (a - 1)) +
          m * (Monoid.elementOrderSum H - Monoid.elementOrderSum K) := by
  classical
  intro a m K; let M := oddBase hC
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite M; let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite K; let e : M × H ≃ G :=
    Equiv.ofBijective (fun p : M × H ↦ (p.1 : G) * (p.2 : G)) (oddBase_isComplement' hC H)
  have hMcard : Nat.card M = m := oddBase_card hC; have hKprops := subgroupOf_sylow_two_props hC H
  have hKcyc := hKprops.1; have : IsCyclic M := oddBase_isCyclic hC
  have hcoset_in : ∀ h ∈ Finset.univ.filter (· ∈ K),
      ∑ u : M, orderOf ((u : G) * (h : G)) =
        Nat.cyclicElementOrderSum m * orderOf h := fun h hh ↦ by
    have hterm : ∀ u : M, orderOf ((u : G) * (h : G)) = orderOf u * orderOf h := fun u ↦ by
      have hu_dvd : orderOf (u : G) ∣ m := by
        dsimp only [m]; rw [← oddBase_card hC, Subgroup.orderOf_coe]
        exact orderOf_dvd_natCard u
      have hh_dvd : orderOf (h : G) ∣ 2 ^ a := by
        dsimp only [a]; rw [← sylow_two_card H, Subgroup.orderOf_coe]
        exact orderOf_dvd_natCard h
      have hcop : Nat.Coprime (orderOf (u : G)) (orderOf (h : G)) :=
        ((coprime_ordCompl_two_pow (G := G) a).coprime_dvd_left hu_dvd).coprime_dvd_right hh_dvd
      simpa [Subgroup.orderOf_coe] using
        (commute_of_mem_isCyclic (oddBase_le hC u.2) (Finset.mem_filter.mp hh).2
          ).orderOf_mul_eq_mul_orderOf_of_coprime hcop
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.sum_mul,
      ← Monoid.elementOrderSum_eq_sum, IsCyclic.elementOrderSum_eq M, hMcard]
  have hcoset_out : ∀ h ∈ Finset.univ.filter (· ∉ K),
      ∑ u : M, orderOf ((u : G) * (h : G)) = m * orderOf h := fun h hh ↦ by
    have hterm : ∀ u : M, orderOf ((u : G) * (h : G)) = orderOf h := fun u ↦
      (orderOf_oddBase_mul_of_not_mem hZ hC u.2 (Finset.mem_filter.mp hh).2).trans
        (Subgroup.orderOf_coe h)
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hMcard]
  have hKsum : ∑ h ∈ Finset.univ.filter (· ∈ K), orderOf h = Monoid.elementOrderSum K := by
    rw [Monoid.elementOrderSum_eq_sum]
    exact Finset.sum_bij (fun h hh ↦ ⟨h, (Finset.mem_filter.mp hh).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg (fun x : K ↦ (x : H)) h)
      (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun x hx ↦ (Subgroup.orderOf_coe (⟨x, (Finset.mem_filter.mp hx).2⟩ : K)).symm ▸ rfl)
  have hnotK : ∑ h ∈ Finset.univ.filter (· ∉ K), orderOf h =
      Monoid.elementOrderSum H - Monoid.elementOrderSum K := by
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K) (fun h : H ↦ orderOf h)
    rw [← Monoid.elementOrderSum_eq_sum, hKsum] at hs; omega
  have hsum_eq : Monoid.elementOrderSum G = Nat.cyclicElementOrderSum m *
      Nat.cyclicElementOrderSum (2 ^ (a - 1)) +
      m * (Monoid.elementOrderSum H - Monoid.elementOrderSum K) := by
    rw [Monoid.elementOrderSum_eq_sum, ← Fintype.sum_equiv e
        (fun p : M × H ↦ orderOf ((p.1 : G) * (p.2 : G))) orderOf (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := (· ∈ K)) (f := fun h : H ↦ ∑ u : M, orderOf ((u : G) * (h : G))),
      Finset.sum_congr rfl hcoset_in, Finset.sum_congr rfl hcoset_out, ← Finset.mul_sum,
      ← Finset.mul_sum, hKsum, hnotK, IsCyclic.elementOrderSum_eq K, hKprops.2.2]
  have hCsum : Monoid.elementOrderSum C = Nat.cyclicElementOrderSum m *
      Nat.cyclicElementOrderSum (2 ^ (a - 1)) := by
    rw [IsCyclic.elementOrderSum_eq C, card_C_eq hC, mul_comm (2 ^ (a - 1)) m,
      (coprime_ordCompl_two_pow (G := G) (a - 1)).cyclicElementOrderSum_mul]
  exact ⟨hCsum ▸ hsum_eq, hsum_eq⟩

/-- **Equation `(4)`** (`\label{eq-index2b}`, `Largesum.tex:411`):
$\psi'(G) = \frac{\psi(2^{a-1})}{\psi(2^a)} + \frac{m}{\psi(m)} \cdot
\frac{\psi(H) - \psi(K)}{\psi(2^a)}$. -/
theorem eq_index2b {G : Type*} [Group G] [Finite G] (hZ : NoCyclicSylowInCenter G)
    {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) (H : Sylow 2 G) :
    let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
    let K := C.subgroupOf (H : Subgroup G)
    Group.normalizedElementOrderSum G =
      (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ) / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) +
        ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
          (((Monoid.elementOrderSum H : ℚ) - (Monoid.elementOrderSum K : ℚ)) /
            (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) := by
  intro a m K; have hsum := (eq_index2a hZ hC H).2
  have hle := elementOrderSum_subgroupOf_le_sylow_two C H
  have hcycG : Nat.cyclicElementOrderSum (Nat.card G) =
      Nat.cyclicElementOrderSum m * Nat.cyclicElementOrderSum (2 ^ a) := by
    rw [card_eq_two_pow_mul_ordCompl (G := G), mul_comm (2 ^ a) m,
      (coprime_ordCompl_two_pow (G := G) a).cyclicElementOrderSum_mul]
  have hm_pos : (Nat.cyclicElementOrderSum m : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (Nat.ordCompl_pos 2 Nat.card_pos.ne'))).ne'
  have h2a_pos : (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos two_pos a))).ne'
  dsimp only [a, m, K] at hsum hle hcycG hm_pos h2a_pos ⊢
  rw [Group.normalizedElementOrderSum_def, hsum, hcycG]; push_cast [Nat.cast_sub hle]
  field_simp [hm_pos, h2a_pos]

end OrderSumIdentities

section Table3Realizations

private lemma table3_psiPrime_of_three_mul {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) {Δ : ℚ} (hH3 : (3 : ℚ) * (Monoid.elementOrderSum H : ℚ) =
      (2 : ℚ) ^ (2 * (Nat.card G).factorization 2 - 1) + 1 + Δ) :
    let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
    Group.normalizedElementOrderSum G =
      ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
        ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) * (Δ / ((2 : ℚ) ^ (2 * a + 1) + 1)) := by
  intro a m; have ha := one_le_fact2 hC
  have hpow : ∀ k, (3 : ℚ) * Nat.cyclicElementOrderSum (2 ^ k) = (2 : ℚ) ^ (2 * k + 1) + 1 :=
    fun k ↦ by exact_mod_cast Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow k
  have h1 := hpow (a - 1); rw [show 2 * (a - 1) + 1 = 2 * a - 1 by omega] at h1
  have h2 := hpow a; have hK := subgroupOf_sylow_two_props hC H; have hKcyc := hK.1
  have hK3 : (3 : ℚ) * (Monoid.elementOrderSum (C.subgroupOf (H : Subgroup G)) : ℚ) =
      (2 : ℚ) ^ (2 * a - 1) + 1 := by rw [IsCyclic.elementOrderSum_eq _, hK.2.2, h1]
  have hm0 : (Nat.cyclicElementOrderSum m : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (Nat.ordCompl_pos 2 Nat.card_pos.ne'))).ne'
  dsimp only [a, m] at h1 h2 hK3 hm0 ⊢; rw [eq_index2b hZ hC H]
  rw [show (Nat.cyclicElementOrderSum (2 ^ ((Nat.card G).factorization 2 - 1)) : ℚ) =
      ((2 : ℚ) ^ (2 * (Nat.card G).factorization 2 - 1) + 1) / 3 by linarith,
    show (Nat.cyclicElementOrderSum (2 ^ (Nat.card G).factorization 2) : ℚ) =
      ((2 : ℚ) ^ (2 * (Nat.card G).factorization 2 + 1) + 1) / 3 by linarith,
    show (Monoid.elementOrderSum H : ℚ) -
      Monoid.elementOrderSum (C.subgroupOf (H : Subgroup G)) = Δ / 3 by linarith]
  field_simp [show (2 : ℚ) ^ (2 * (Nat.card G).factorization 2 + 1) + 1 ≠ 0 by positivity, hm0]
private lemma table3_psiPrime_nat {G H₀ : Type*} [Group G] [Finite G] [Group H₀]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) (e : H ≃* H₀) {d : ℕ}
    (hd : 3 * Monoid.elementOrderSum H₀ = 2 ^ (2 * (Nat.card G).factorization 2 - 1) + d + 1) :
    let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
    Group.normalizedElementOrderSum G =
      ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
        ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) * ((d : ℚ) / ((2 : ℚ) ^ (2 * a + 1) + 1)) :=
  have : Finite H₀ := Finite.of_equiv H e.toEquiv
  table3_psiPrime_of_three_mul hZ hC H (by
    have h := (congrArg (3 * ·) (Monoid.elementOrderSum_congr e)).trans hd
    rw [add_right_comm] at h; exact_mod_cast h)
private lemma table3_psiPrime_add_five {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) (H : Sylow 2 G)
    (hH3 : 3 * Monoid.elementOrderSum H = 2 ^ (2 * (Nat.card G).factorization 2) + 5) :
    let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
    Group.normalizedElementOrderSum G =
      ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
        ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
          (((2 : ℚ) ^ (2 * a - 1) + 4) / ((2 : ℚ) ^ (2 * a + 1) + 1)) := by
  have ha := one_le_fact2 hC; refine table3_psiPrime_of_three_mul hZ hC H ?_
  have hq : (3 : ℚ) * Monoid.elementOrderSum H =
      (2 : ℚ) ^ (2 * (Nat.card G).factorization 2) + 5 := by exact_mod_cast hH3
  have : (2 : ℚ) ^ (2 * (Nat.card G).factorization 2) =
      2 * (2 : ℚ) ^ (2 * (Nat.card G).factorization 2 - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  linarith
private lemma map_mem_iff_mem {G H₀ : Type*} [Group G] [Group H₀] (C : Subgroup G)
    (H : Sylow 2 G) (eH : H ≃* H₀) (h : H) :
    eH h ∈ (C.subgroupOf (H : Subgroup G)).map eH.toMonoidHom ↔ (h : G) ∈ C :=
  ⟨fun ⟨_, hx, hxe⟩ ↦ eH.injective hxe ▸ hx, fun hh ↦ ⟨h, hh, rfl⟩⟩
private lemma eq_of_zpowers_card {H₀ : Type*} [Group H₀] {K' B : Subgroup H₀} [Finite B]
    {g : H₀} (hz : Subgroup.zpowers g = K') (hg : g ∈ B) (hcard : Nat.card B ≤ Nat.card K') :
    K' = B := Subgroup.eq_of_le_of_card_ge (hz ▸ Subgroup.zpowers_le.mpr hg) hcard
private lemma mulEquivSemidirectOfAct {G H₀ : Type*} [Group G] [Finite G] [Group H₀]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) (eH : H ≃* H₀) {m₀ : ℕ} (hm₀ : ordCompl[2] (Nat.card G) = m₀)
    (act : H₀ →* MulAut (Multiplicative (ZMod m₀)))
    (hact : ∀ h : H, ((h : G) ∈ C → act (eH h) = 1) ∧ ((h : G) ∉ C → act (eH h) = zmodInvAut m₀)) :
    Nonempty (G ≃* Multiplicative (ZMod m₀) ⋊[act] H₀) := by
  set M := oddBase hC; have : IsCyclic M := oddBase_isCyclic hC
  obtain ⟨u₀, hu₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic M›
  let eM := zmodMulEquivOfGenerator (g := u₀) (fun x ↦ hu₀ ▸ Subgroup.mem_top x)
    ((oddBase_card hC).trans hm₀)
  let fn : Multiplicative (ZMod m₀) →* G := M.subtype.comp eM.toMonoidHom
  let φ := lift fn ((H : Subgroup G).subtype.comp eH.symm.toMonoidHom) fun b ↦
    MonoidHom.ext fun x ↦ by
      set h : H := eH.symm b; change fn (act b x) = (h : G) * fn x * (h : G)⁻¹
      by_cases hhC : (h : G) ∈ C
      · rw [show b = eH h from (eH.apply_symm_apply b).symm, (hact h).1 hhC, MulAut.one_apply]
        change (eM x : G) = (h : G) * (eM x : G) * (h : G)⁻¹
        rw [(commute_of_mem_isCyclic hhC (oddBase_le hC (eM x).2)).eq, mul_inv_cancel_right]
      · rw [show b = eH h from (eH.apply_symm_apply b).symm, (hact h).2 hhC,
          zmodInvAut_apply, map_inv]; exact (conj_oddBase_eq_inv hZ hC hhC (fn x) (eM x).2).symm
  have hc : (φ : _ → G) = (fun p : M × H ↦ (p.1 : G) * (p.2 : G)) ∘
      (Equiv.prodCongr eM.toEquiv eH.symm.toEquiv) ∘ equivProd := rfl
  exact ⟨(MulEquiv.ofBijective φ (hc ▸ ((oddBase_isComplement' hC H).comp
    (eM.bijective.prodMap eH.symm.bijective)).comp equivProd.bijective)).symm⟩
private lemma mulEquivSemidirect_of_map_eq_base {G N : Type*} [Group G] [Finite G] [Group N]
    {φ : Multiplicative (ZMod 2) →* MulAut N} (hZ : NoCyclicSylowInCenter G) {C : Subgroup G}
    [IsCyclic C] (hC : C.index = 2) (H : Sylow 2 G) (e : H ≃* N ⋊[φ] Multiplicative (ZMod 2))
    (hK'eq : (C.subgroupOf (H : Subgroup G)).map e.toMonoidHom = rightHom.ker) {m₀ : ℕ}
    (hm₀ : ordCompl[2] (Nat.card G) = m₀)
    (act : N ⋊[φ] Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod m₀)))
    (hact : ∀ g, act g = zmodTwoInvAction m₀ g.right) :
    Nonempty (G ≃* Multiplicative (ZMod m₀) ⋊[act] (N ⋊[φ] Multiplicative (ZMod 2))) := by
  have hpar : ∀ h : H, rightHom (e h) = 1 ↔ (h : G) ∈ C := fun h ↦ by
    change e h ∈ rightHom.ker ↔ _; rw [← hK'eq, map_mem_iff_mem]
  exact mulEquivSemidirectOfAct hZ hC H e hm₀ act fun h ↦
    ⟨fun hhC ↦ by rw [hact, show (e h).right = 1 from (hpar h).mpr hhC, map_one],
      fun hhC ↦ by rw [hact]; exact zmodTwoInvAction_of_ne_one m₀ (mt (hpar h).mp hhC)⟩
private lemma mulEquiv_of_m_eq_one {H₀ : Type*} [Group H₀] {m : ℕ} (hm : m = 1)
    (φ : H₀ →* MulAut (Multiplicative (ZMod m))) :
    Nonempty ((Multiplicative (ZMod m) ⋊[φ] H₀) ≃* H₀) := by
  subst hm; exact ⟨MulEquiv.ofBijective rightHom
    ⟨fun _ _ h ↦ SemidirectProduct.ext (Subsingleton.elim _ _) h, fun y ↦ ⟨.inr y, rfl⟩⟩⟩
private lemma closure_pair_eq_top_of_card_eq_two_mul {H : Type*} [Group H] [Finite H]
    {K : Subgroup H} {a b : H} (hKa : Subgroup.zpowers a = K) (hb : b ∉ K)
    (hcard : Nat.card H = 2 * Nat.card K) : Subgroup.closure ({a, b} : Set H) = ⊤ := by
  let S := Subgroup.closure ({a, b} : Set H)
  have hKS : K < S := lt_of_le_of_ne (hKa ▸ Subgroup.zpowers_le.mpr
    (Subgroup.subset_closure (by simp))) fun h ↦ hb (h ▸ Subgroup.subset_closure (by simp))
  obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le hKS.le; obtain ⟨r, hr⟩ := S.card_subgroup_dvd_card
  rw [hcard, mul_comm 2, hq, mul_assoc] at hr
  have hq1 : q ≠ 1 := fun h1 ↦
    hKS.ne (Subgroup.eq_of_le_of_card_ge hKS.le (by rw [hq, h1, mul_one]))
  have hq2 : q = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨r, mul_left_cancel₀ Nat.card_pos.ne' hr⟩ with
      h | h <;> omega
  exact Subgroup.eq_top_of_card_eq S (by rw [hq, hq2, hcard, mul_comm])
private lemma exists_gen_map_subgroupOf {G H₀ : Type*} [Group G] [Finite G] [Group H₀]
    {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) (H : Sylow 2 G) (eH : H ≃* H₀) :
    let K' := (C.subgroupOf (H : Subgroup G)).map eH.toMonoidHom
    ∃ g₀ : K', orderOf (g₀ : H₀) = 2 ^ ((Nat.card G).factorization 2 - 1) ∧
      Subgroup.zpowers (g₀ : H₀) = K' ∧ Nat.card K' = 2 ^ ((Nat.card G).factorization 2 - 1) := by
  intro K'; have hK := subgroupOf_sylow_two_props hC H; have : IsCyclic (C.subgroupOf ↑H) := hK.1
  let eK := Subgroup.equivMapOfInjective (C.subgroupOf (H : Subgroup G)) eH.toMonoidHom eH.injective
  have : Finite K' := Finite.of_equiv _ eK.toEquiv
  have : IsCyclic K' := isCyclic_of_surjective eK eK.surjective
  have hK'card : Nat.card K' = 2 ^ ((Nat.card G).factorization 2 - 1) := by
    rw [Nat.card_congr eK.symm.toEquiv, hK.2.2]
  obtain ⟨g₀, hord, hz⟩ := exists_gen_ord K'; exact ⟨g₀, hord.trans hK'card, hz, hK'card⟩
private lemma two_dvd_of_zpow_sq_eq_one {H : Type*} [Group H] {x y : H} {k : ℕ} (hk : 2 ≤ k)
    (hx : orderOf x = 2 ^ k) {z : ℤ} (hz : x ^ z = y) (hy : y * y = 1) : (2 : ℤ) ∣ z := by
  have h0 : x ^ (2 * z) = 1 := by rw [mul_comm, zpow_mul, zpow_two, hz, hy]
  have h1 : ((2 ^ k : ℕ) : ℤ) ∣ 2 * z := by simpa [hx] using orderOf_dvd_iff_zpow_eq_one.mpr h0
  have h2pow : ((2 ^ k : ℕ) : ℤ) = 2 * 2 ^ (k - 1) := by
    norm_cast; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  exact dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : k - 1 ≠ 0))
    ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp (h2pow ▸ h1))
private lemma dihedral_mulEquiv_of_inv_gen {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    {k₀ s₀ : G} (hk₀C : k₀ ∈ C) (hk₀_ord : orderOf k₀ = 2 ^ ((Nat.card G).factorization 2 - 1))
    (hs₀_notC : s₀ ∉ C) (hs₀_sq : s₀ * s₀ = 1) (hs₀_conj : s₀ * k₀ * s₀⁻¹ = k₀⁻¹) :
    Nonempty (G ≃* DihedralGroup (ordCompl[2] (Nat.card G) *
      2 ^ ((Nat.card G).factorization 2 - 1))) := by
  have : IsCyclic (oddBase hC) := oddBase_isCyclic hC
  obtain ⟨u₀, hu₀_ord', _⟩ := exists_gen_ord (oddBase hC)
  have hu₀_ord : orderOf (u₀ : G) = ordCompl[2] (Nat.card G) := hu₀_ord'.trans (oddBase_card hC)
  have hcomm := commute_of_mem_isCyclic (oddBase_le hC u₀.2) hk₀C
  let c₀ := (u₀ : G) * k₀; let t₀ := s₀ * c₀
  have hc₀_ord : orderOf c₀ = ordCompl[2] (Nat.card G) * 2 ^ ((Nat.card G).factorization 2 - 1) :=
    hu₀_ord ▸ hk₀_ord ▸ hcomm.orderOf_mul_eq_mul_orderOf_of_coprime
      (hu₀_ord ▸ hk₀_ord ▸ coprime_ordCompl_two_pow _)
  have hc₀_conj : s₀ * c₀ * s₀⁻¹ = c₀⁻¹ := by
    rw [show s₀ * ((u₀ : G) * k₀) * s₀⁻¹ = (s₀ * (u₀ : G) * s₀⁻¹) * (s₀ * k₀ * s₀⁻¹) by group,
      conj_oddBase_eq_inv hZ hC hs₀_notC u₀ u₀.2, hs₀_conj,
      show ((u₀ : G) * k₀)⁻¹ = (k₀ * (u₀ : G))⁻¹ by rw [hcomm.eq], mul_inv_rev]
  have ht₀_sq : t₀ * t₀ = 1 := by
    rw [show t₀ * t₀ = (s₀ * c₀ * s₀⁻¹) * c₀ by
      dsimp only [t₀]; rw [inv_eq_of_mul_eq_one_right hs₀_sq]; group, hc₀_conj, inv_mul_cancel]
  have hst_ord : orderOf (s₀ * t₀) =
      ordCompl[2] (Nat.card G) * 2 ^ ((Nat.card G).factorization 2 - 1) := by
    dsimp only [t₀]; rwa [← mul_assoc, hs₀_sq, one_mul]
  have hgen1 := closure_pair_eq_top_of_card_eq_two_mul (Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (C.mul_mem (oddBase_le hC u₀.2) hk₀C)) (by
      rw [Nat.card_zpowers, hc₀_ord, card_C_eq hC, mul_comm])) hs₀_notC
    (by rw [← C.card_mul_index, hC, mul_comm])
  have hc₀_mem : c₀ ∈ Subgroup.closure ({s₀, t₀} : Set G) := by
    rw [← show s₀ * t₀ = c₀ by dsimp only [t₀]; rw [← mul_assoc, hs₀_sq, one_mul]]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hgen2 : Subgroup.closure ({s₀, t₀} : Set G) = ⊤ := eq_top_iff.mpr <| hgen1 ▸
    (Subgroup.closure_le _).mpr fun x hx ↦ hx.elim (fun h ↦ h ▸ hc₀_mem)
      (fun h ↦ Subgroup.subset_closure (by simp only [Set.mem_singleton_iff] at h; simp [h]))
  exact ⟨(TauCeti.dihedralGroupMulEquiv hs₀_sq ht₀_sq (fun h1 ↦ hs₀_notC (h1 ▸ C.one_mem))
    (fun h1 ↦ hs₀_notC ((eq_inv_of_mul_eq_one_left h1).symm ▸
      C.inv_mem (C.mul_mem (oddBase_le hC u₀.2) hk₀C))) hst_ord hgen2).symm⟩
private noncomputable def dihedralOneMulEquiv : DihedralGroup 1 ≃* Multiplicative (ZMod 2) :=
  (zmodMulEquivOfGenerator (g := DihedralGroup.sr (0 : ZMod 1)) (fun x ↦
    Subgroup.mem_zpowers_iff.mpr (by
      rcases x with i | i <;> rw [Subsingleton.elim i 0]; exacts [⟨0, rfl⟩, ⟨1, zpow_one _⟩]))
    (by rw [DihedralGroup.nat_card, mul_one])).symm
private lemma case_cyclic_iso {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) [hHcyc : IsCyclic H] :
    1 < ordCompl[2] (Nat.card G) ∧
      Nonempty (H ≃* Multiplicative (ZMod (2 ^ (Nat.card G).factorization 2))) ∧
      (∀ ha : 1 ≤ (Nat.card G).factorization 2, Nonempty (G ≃* SplitMetacyclicGroup
        (ordCompl[2] (Nat.card G)) (2 ^ (Nat.card G).factorization 2)
        (invUnit _) (invUnit_pow_two_pow _ ha))) ∧
      ((Nat.card G).factorization 2 = 1 →
        Nonempty (G ≃* DihedralGroup (ordCompl[2] (Nat.card G)))) := by
  let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
  have ha := one_le_fact2 hC
  have hm1 : 1 < m := by
    by_contra hm_le
    have hm_eq : m = 1 := by have := Nat.ordCompl_pos 2 Nat.card_pos.ne' (n := Nat.card G); omega
    have hHcard : Nat.card (H : Subgroup G) = Nat.card G := by
      rw [sylow_two_card H]
      nth_rw 2 [card_eq_two_pow_mul_ordCompl (G := G)]
      change 2 ^ a = 2 ^ a * m; rw [hm_eq, mul_one]
    have hHtop : (H : Subgroup G) = ⊤ := Subgroup.eq_top_of_card_eq _ hHcard
    have : IsCyclic (⊤ : Subgroup G) := hHtop ▸ hHcyc
    have : IsCyclic G := isCyclic_of_surjective _ (Subgroup.topEquiv (G := G)).surjective
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [card_eq_two_pow_mul_ordCompl (G := G)]; change 1 < 2 ^ a * m; rw [hm_eq, mul_one]
      exact Nat.one_lt_pow (by omega : a ≠ 0) one_lt_two)
    exact not_isCyclic_of_noCyclicSylowInCenter hZ ‹IsCyclic G›
  obtain ⟨h₀, hh₀_top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hHcyc
  have : IsCyclic (oddBase hC) := oddBase_isCyclic hC
  obtain ⟨u₀, hu₀_ord', _⟩ := exists_gen_ord (oddBase hC)
  have hu₀_ord : orderOf (u₀ : G) = m := hu₀_ord'.trans (oddBase_card hC)
  have hh₀_ord : orderOf (h₀ : G) = 2 ^ a := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_zpowers_eq_top hh₀_top, sylow_two_card]
  have hh₀_notC : (h₀ : G) ∉ C := fun hh₀C ↦ not_sylow_two_le hC H fun x hx ↦ by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hh₀_top ▸ Subgroup.mem_top (⟨x, hx⟩ : H))
    rw [show x = (h₀ : G) ^ z from (congrArg Subtype.val hz).symm]; exact zpow_mem hh₀C z
  refine ⟨hm1, ⟨(zmodMulEquivOfGenerator (g := h₀)
    (fun x ↦ hh₀_top ▸ Subgroup.mem_top x) (sylow_two_card H)).symm⟩, fun ha' ↦ ?_, fun ha1 ↦ ?_⟩
  · have hconj' : (h₀ : G) * (u₀ : G) * (h₀ : G)⁻¹ =
        (u₀ : G) ^ (ZMod.cast ((invUnit m : (ZMod m)ˣ) : ZMod m) : ℤ) := by
      rw [conj_oddBase_eq_inv hZ hC hh₀_notC u₀ u₀.2, ← zpow_neg_one (u₀ : G), eq_comm,
        zpow_eq_zpow_iff_modEq, hu₀_ord, ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast,
        invUnit_def, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    have hdisj : Subgroup.zpowers (u₀ : G) ⊓ Subgroup.zpowers (h₀ : G) = ⊥ :=
      disjoint_iff.mp (Subgroup.disjoint_of_coprime_natCard (by
        rw [Nat.card_zpowers, Nat.card_zpowers, hu₀_ord, hh₀_ord]
        exact coprime_ordCompl_two_pow a))
    exact ⟨(SplitMetacyclicGroup.mulEquivOfOrder (Nat.ordCompl_pos 2 Nat.card_pos.ne').ne'
      (pow_ne_zero a two_ne_zero) (invUnit_pow_two_pow m ha') hu₀_ord hh₀_ord hconj' hdisj
      (card_eq_two_pow_mul_ordCompl.trans (mul_comm _ _))).symm⟩
  · have hbb : (h₀ : G) * (h₀ : G) = 1 := by
      rw [← sq]; have h := hh₀_ord ▸ pow_orderOf_eq_one (h₀ : G); dsimp only [a] at h
      rwa [ha1, pow_one] at h
    have hiso1 := dihedral_mulEquiv_of_inv_gen hZ hC C.one_mem (by rw [orderOf_one, ha1]; rfl)
      hh₀_notC hbb (by simp)
    rwa [show 2 ^ ((Nat.card G).factorization 2 - 1) = 1 by rw [ha1]; rfl, mul_one] at hiso1
private lemma case_abelian_iso {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) (ha2 : 2 ≤ (Nat.card G).factorization 2)
    (heH : Nonempty (H ≃* Multiplicative (ZMod 2) ×
      Multiplicative (ZMod (2 ^ ((Nat.card G).factorization 2 - 1))))) :
    Nonempty (G ≃* Multiplicative (ZMod (2 ^ ((Nat.card G).factorization 2 - 1))) ×
      DihedralGroup (ordCompl[2] (Nat.card G))) := by
  let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G); obtain ⟨eH⟩ := heH
  have hKprops := subgroupOf_sylow_two_props hC H; let K := C.subgroupOf (H : Subgroup G)
  have : IsCyclic K := hKprops.1
  obtain ⟨k₀, hk₀_top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic K›
  obtain ⟨h₁, hh₁_notK, hh₁_sq⟩ : ∃ h₁ : H, h₁ ∉ K ∧ h₁ * h₁ = 1 := by
    by_cases ha_eq : a = 2
    · obtain ⟨h₁, hh₁⟩ := exists_notMem_of_card_lt (K := K) (by
        rw [← K.card_mul_index, hKprops.2.1]; exact lt_mul_of_one_lt_right Nat.card_pos one_lt_two)
      have heH' : H ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (2 - 1))) := by
        have ha' : (Nat.card G).factorization 2 = 2 := ha_eq; rw [ha'] at eH; exact eH
      exact ⟨h₁, hh₁, heH'.injective (by rw [map_mul, map_one]; exact (by decide : ∀ p :
        Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (2 - 1))), p * p = 1) _)⟩
    · have hk₀_ord : orderOf (k₀ : H) = 2 ^ (a - 1) := by
        rw [Subgroup.orderOf_coe, orderOf_eq_card_of_zpowers_eq_top hk₀_top, hKprops.2.2]
      let h₁ : H := eH.symm (ofAdd 1, 1)
      have hh₁_sq : h₁ * h₁ = 1 := eH.injective (Prod.ext (by
        rw [map_mul, Prod.fst_mul, map_one, Prod.fst_one, MulEquiv.apply_symm_apply]
        exact (by decide : ofAdd (1 : ZMod 2) * ofAdd 1 = 1)) (by simp [h₁]))
      refine ⟨h₁, fun hh₁K ↦ ?_, hh₁_sq⟩
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hk₀_top ▸ Subgroup.mem_top (⟨h₁, hh₁K⟩ : K))
      obtain ⟨t, ht⟩ :=
        two_dvd_of_zpow_sq_eq_one (by omega) hk₀_ord (congrArg Subtype.val hz) hh₁_sq
      have hf1 : (eH h₁).1 = 1 := by
        rw [show h₁ = (k₀ : H) ^ z from (congrArg Subtype.val hz).symm, ht, mul_comm 2 t,
          zpow_mul, zpow_two, map_mul]
        exact (by decide : ∀ x : Multiplicative (ZMod 2), x * x = 1) _
      rw [MulEquiv.apply_symm_apply] at hf1; exact absurd (ofAdd.injective hf1) (by decide)
  let eK := zmodMulEquivOfGenerator (g := k₀) (fun x ↦ hk₀_top ▸ Subgroup.mem_top x) hKprops.2.2
  let f₁ : Multiplicative (ZMod (2 ^ (a - 1))) →* G :=
    (H : Subgroup G).subtype.comp (K.subtype.comp eK)
  have : IsCyclic (oddBase hC) := oddBase_isCyclic hC
  obtain ⟨u₀, hu₀_ord', _⟩ := exists_gen_ord (oddBase hC)
  have hu₀_ord : orderOf (u₀ : G) = m := hu₀_ord'.trans (oddBase_card hC)
  have hs : (h₁ : G) * (h₁ : G) = 1 := congrArg Subtype.val hh₁_sq
  have hconj_u : (h₁ : G) * (u₀ : G) * (h₁ : G)⁻¹ = (u₀ : G)⁻¹ :=
    conj_oddBase_eq_inv hZ hC (fun hm ↦ hh₁_notK hm) u₀ u₀.2
  have ht : ((h₁ : G) * (u₀ : G)) * ((h₁ : G) * (u₀ : G)) = 1 := by
    rw [show (h₁ : G) * (u₀ : G) * ((h₁ : G) * (u₀ : G)) =
        ((h₁ : G) * (u₀ : G) * (h₁ : G)⁻¹) * (u₀ : G) by
      rw [inv_eq_of_mul_eq_one_right hs]; group, hconj_u, inv_mul_cancel]
  let f₂ : DihedralGroup m →* G := TauCeti.dihedralHom (n := m) hs ht
    (by rw [← mul_assoc, hs, one_mul, ← hu₀_ord, pow_orderOf_eq_one])
  have hHcomm := eH.symm.surjective.isMulCommutative
  have hf_comm : ∀ x y, Commute (f₁ x) (f₂ y) := fun x y ↦ by
    have hk_h1 : Commute (f₁ x) (h₁ : G) := congrArg Subtype.val (hHcomm.is_comm.comm (eK x : H) h₁)
    have hk_u0 := commute_of_mem_isCyclic (C := C) (eK x).2 (oddBase_le hC u₀.2)
    rcases y with i | i
    · rw [TauCeti.dihedralHom_r, ← mul_assoc, hs, one_mul]; exact hk_u0.zpow_right _
    · rw [TauCeti.dihedralHom_sr, ← mul_assoc, hs, one_mul]
      exact hk_h1.mul_right (hk_u0.zpow_right _)
  let φ : Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup m →* G :=
    { toFun := fun p ↦ f₁ p.1 * f₂ p.2, map_one' := by simp
      map_mul' := fun p q ↦ by
        change f₁ (p.1 * q.1) * f₂ (p.2 * q.2) = _
        rw [map_mul, map_mul, mul_assoc (f₁ p.1), ← mul_assoc (f₁ q.1), (hf_comm q.1 p.2).eq]
        group }
  have hbot : ∀ {u v : G}, u ∈ (H : Subgroup G) → v ∈ oddBase hC → u * v = 1 → u = 1 :=
    fun {u v} hu hv huv ↦ Subgroup.mem_bot.mp <| (oddBase_isComplement' hC H).disjoint.eq_bot ▸
      ⟨(eq_inv_of_mul_eq_one_left huv) ▸ (oddBase hC).inv_mem hv, hu⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun ⟨x, y⟩ hxy ↦ by
    change f₁ x * f₂ y = 1 at hxy; rcases y with i | i
    · rw [TauCeti.dihedralHom_r, ← mul_assoc, hs, one_mul] at hxy
      have hm := hbot (eK x : H).2 ((oddBase hC).zpow_mem u₀.2 _) hxy
      have hu1 : (u₀ : G) ^ (ZMod.cast i : ℤ) = 1 := by rwa [show f₁ x = 1 from hm, one_mul] at hxy
      rw [← zpow_zero (u₀ : G), zpow_eq_zpow_iff_modEq, hu₀_ord, ← ZMod.intCast_eq_intCast_iff,
        ZMod.intCast_zmod_cast, Int.cast_zero] at hu1
      exact Prod.ext (((H : Subgroup G).subtype_injective.comp (K.subtype_injective.comp
        eK.injective)) (hm.trans (map_one f₁).symm)) (congrArg DihedralGroup.r hu1)
    · rw [TauCeti.dihedralHom_sr, ← mul_assoc (h₁ : G), hs, one_mul, ← mul_assoc] at hxy
      have hm := hbot ((H : Subgroup G).mul_mem (eK x : H).2 h₁.2)
        ((oddBase hC).zpow_mem u₀.2 _) hxy
      have hm' : (h₁ : H) = (eK x : H)⁻¹ := Subtype.ext (eq_inv_of_mul_eq_one_right hm)
      exact absurd (hm' ▸ K.inv_mem (eK x).2) hh₁_notK
  have : NeZero m := ⟨(Nat.ordCompl_pos 2 Nat.card_pos.ne').ne'⟩
  have : NeZero (2 ^ (a - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  let _ := Fintype.ofFinite (Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup m)
  let _ := Fintype.ofFinite G
  exact ⟨(MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
      Nat.card_congr toAdd, Nat.card_zmod, DihedralGroup.nat_card,
      card_eq_two_pow_mul_ordCompl (G := G)]
    change 2 ^ (a - 1) * (2 * m) = 2 ^ a * m
    rw [show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    ring⟩)).symm⟩
private lemma case_modular_iso {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) (ha4 : 4 ≤ (Nat.card G).factorization 2)
    (heH : Nonempty (H ≃* ModularMaximalCyclicGroup 2 ((Nat.card G).factorization 2 - 3))) :
    let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
    Nonempty (G ≃* Multiplicative (ZMod m) ⋊[(zmodTwoInvAction m).comp rightHom]
        ModularMaximalCyclicGroup 2 (a - 3)) ∧
      (m = 3 → Nonempty (G ≃* C3SemidirectMod2 (a - 3))) := by
  intro a m; obtain ⟨eH⟩ := heH; set k := a - 3; have ha_eq : a - 1 = k + 2 := by omega
  obtain ⟨g₀, hg₀_ord, hg₀_zpow, hK'card⟩ := exists_gen_map_subgroupOf hC H eH
  let g₀H : ModularMaximalCyclicGroup 2 k := g₀.1
  have hg₀_ord' : orderOf g₀H = 2 ^ (a - 1) := hg₀_ord
  let s₁ : ModularMaximalCyclicGroup 2 k := SplitMetacyclicGroup.s _ _ _ _
  have hs₁_sq : s₁ ^ 2 = 1 := by
    dsimp only [s₁]; rw [sq, SplitMetacyclicGroup.s_def, ← map_mul]
    exact congrArg _ (by decide : ofAdd (1 : ZMod 2) * ofAdd 1 = 1)
  have hs₁_notMem : s₁ ∉ (C.subgroupOf (H : Subgroup G)).map eH.toMonoidHom := fun hs₁K ↦ by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg₀_zpow.symm ▸ hs₁K)
    obtain ⟨t, ht⟩ := two_dvd_of_zpow_sq_eq_one (by omega) hg₀_ord' hz (by rwa [← sq])
    have hr1 : rightHom (g₀H ^ z) = 1 := by
      rw [ht, zpow_mul, zpow_two, map_zpow, map_mul]
      exact (by rw [(by decide : ∀ y : Multiplicative (ZMod 2), y * y = 1), one_zpow] :
        (rightHom g₀H * rightHom g₀H) ^ t = 1)
    rw [hz] at hr1; exact absurd (ofAdd.injective hr1) (by decide)
  have hconj : s₁ * g₀H * s₁⁻¹ = g₀H ^ (2 ^ (a - 2) + 1) := by
    have hch : 2 ^ (k + 2) ∣ (2 ^ (k + 1) + 1).choose 2 * 2 ^ (k + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_assoc _ (dvd_pow_self 2 (by omega)),
        mul_assoc, show 2 ^ (k + 1) / 2 = 2 ^ k by rw [pow_succ, Nat.mul_div_cancel _ two_pos]]
      refine dvd_mul_of_dvd_right ?_ _; rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
    have hch0 : ((2 ^ (k + 1) + 1).choose 2 : ZMod (2 ^ (k + 2))) *
        (2 : ZMod (2 ^ (k + 2))) ^ (k + 1) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hch
    have hr_pow : g₀H.right ^ (2 ^ (k + 1) + 1) = g₀H.right := by
      rw [pow_succ, pow_succ' 2 k, pow_mul, (by decide : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1),
        one_pow, one_mul]
    rw [show a - 2 = k + 1 by omega, inv_eq_of_mul_eq_one_right (by rwa [← sq]),
      ModularMaximalCyclicGroup.pow_eq]
    refine SemidirectProduct.ext (toAdd.injective ?_) ?_
    · dsimp only [s₁]; simp only [mul_left, SplitMetacyclicGroup.left_s,
        SplitMetacyclicGroup.right_s, one_mul, map_one, mul_one]
      rw [← ofAdd_toAdd g₀H.left, SplitMetacyclicGroup.action_ofAdd_one]
      simp only [toAdd_ofAdd, ModularMaximalCyclicGroup.val_scaleUnit, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
      linear_combination -(toAdd g₀H.left * ((toAdd g₀H.right).val : ZMod (2 ^ (k + 2))) * hch0)
    · dsimp only [s₁]; rw [mul_right, mul_right, SplitMetacyclicGroup.right_s, hr_pow]
      exact (by decide : ∀ u v : Multiplicative (ZMod 2), u * v * u = v) _ _
  have hgen := closure_pair_eq_top_of_card_eq_two_mul hg₀_zpow hs₁_notMem
    (by rw [hK'card, ModularMaximalCyclicGroup.nat_card, ← pow_succ']; congr 1; omega)
  let eAuto : ModularMaximalCyclicGroup 2 k ≃* ModularMaximalCyclicGroup 2 (a - 3) :=
    IsPGroup.mulEquivModularTwoPow ha4 hg₀_ord' hs₁_sq hconj (hg₀_zpow.symm ▸ hs₁_notMem) hgen
  have heAg₀ : eAuto g₀H = SplitMetacyclicGroup.a _ _ _ _ := by
    rw [← IsPGroup.mulEquivModularTwoPow_symm_a ha4 hg₀_ord' hs₁_sq hconj
      (hg₀_zpow.symm ▸ hs₁_notMem) hgen, eAuto.apply_symm_apply]
  have hK'eq' :
      (C.subgroupOf (H : Subgroup G)).map (eH.trans eAuto).toMonoidHom = rightHom.ker := by
    refine Subgroup.eq_of_le_of_card_ge (by
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
        (hg₀_zpow.symm ▸ (map_mem_iff_mem C H eH h).mpr hh)
      change rightHom (eAuto (eH h)) = 1
      rw [show eH h = g₀H ^ z from hz.symm, map_zpow, heAg₀, map_zpow]
      change (SplitMetacyclicGroup.a (2 ^ (a - 3 + 2)) 2
        (ModularMaximalCyclicGroup.scaleUnit 2 (a - 3))
        (ModularMaximalCyclicGroup.scaleUnit_pow 2 (a - 3))).right ^ z = 1
      rw [SplitMetacyclicGroup.right_a, one_zpow]) ?_
    rw [card_map _ _ (eH.trans eAuto).injective, (subgroupOf_sylow_two_props hC H).2.2,
      ← SplitMetacyclicGroup.baseSubgroup_def,
      Nat.card_congr (SplitMetacyclicGroup.baseSubgroupMulEquiv _ _ _ _).toEquiv,
      Nat.card_congr toAdd, Nat.card_zmod, ha_eq]
  exact ⟨mulEquivSemidirect_of_map_eq_base hZ hC H (eH.trans eAuto) hK'eq' rfl
      ((zmodTwoInvAction m).comp rightHom) fun _ ↦ rfl,
    fun hm3 ↦ mulEquivSemidirect_of_map_eq_base (m₀ := 3) hZ hC H (eH.trans eAuto) hK'eq' hm3
      (mod2InvAction (a - 3)) (mod2InvAction_apply (a - 3))⟩
private lemma quaternion_two_aut_of_card_four {n : ℕ} (hn : n = 2)
    (K' : Subgroup (QuaternionGroup n)) (hK'cyc : IsCyclic K') (hK'card : Nat.card K' = 4) :
    ∃ eQ : QuaternionGroup n ≃* QuaternionGroup n,
      ∀ x : QuaternionGroup n, eQ x ∈ TauCeti.quaternionRotations n ↔ x ∈ K' := by
  subst hn; have hQ8 : Nat.card (QuaternionGroup 2) = 8 := by rw [QuaternionGroup.nat_card]
  obtain ⟨g₀, hg₀_ord', hg₀_zpow⟩ := exists_gen_ord K'
  have hg₀_ord : orderOf (g₀ : QuaternionGroup 2) = 4 := hg₀_ord'.trans hK'card
  obtain ⟨y₁, hy₁⟩ := exists_notMem_of_card_lt (K := K') (by rw [hK'card, hQ8]; omega)
  have hg2 : orderOf ((g₀ : QuaternionGroup 2) ^ 2) = 2 := by
    rw [orderOf_pow' _ (by decide), hg₀_ord]; decide
  obtain ⟨_, _, huniq⟩ := QuaternionGroup.existsUnique_orderOf_eq_two (by decide : (2 : ℕ) ≠ 0)
  have h8 : ∀ d : ℕ, d ∣ 8 → d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := fun d hd ↦ by
    have := Nat.le_of_dvd (by decide) hd; interval_cases d <;> omega
  have hy₁_ord : orderOf y₁ = 4 := by
    rcases h8 _ (hQ8 ▸ orderOf_dvd_natCard y₁) with h | h | h | h
    · exact absurd (orderOf_eq_one_iff.mp h ▸ K'.one_mem) hy₁
    · exact absurd (((huniq y₁ h).trans (huniq _ hg2).symm) ▸ pow_mem g₀.2 2) hy₁
    · exact h
    · exact absurd ((QuaternionGroup.isCyclic_iff (n := 2)).mp
        (isCyclic_of_orderOf_eq_card y₁ (h.trans hQ8.symm))) (by omega)
  have hy₁_sq : y₁ ^ 2 = (g₀ : QuaternionGroup 2) ^ 2 :=
    (huniq _ (by dsimp only; rw [orderOf_pow' _ (by decide), hy₁_ord]; decide)).trans
      (huniq _ hg2).symm
  have hK'norm : K'.Normal := Subgroup.normal_of_index_eq_two
    (by have := K'.card_mul_index; rw [hK'card, hQ8] at this; omega)
  have hgen := closure_pair_eq_top_of_card_eq_two_mul hg₀_zpow hy₁ (by rw [hQ8, hK'card])
  have hconj : y₁ * (g₀ : QuaternionGroup 2) * y₁⁻¹ = (g₀ : QuaternionGroup 2)⁻¹ := by
    refine (Group.conj_eq_self_or_inv_of_orderOf_four hg₀_ord
      (hg₀_zpow.symm ▸ hK'norm.conj_mem _ g₀.2 y₁)).resolve_left fun hself ↦ ?_
    have hcomm := Group.isMulCommutative_sup_zpowers (mul_inv_eq_iff_eq_mul.mp hself).symm
    have hsup_top : Subgroup.zpowers (g₀ : QuaternionGroup 2) ⊔ Subgroup.zpowers y₁ = ⊤ :=
      eq_top_iff.mpr <| hgen ▸ (Subgroup.closure_le _).mpr <| by
        rintro _ (rfl | rfl)
        · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
        · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    rw [hsup_top] at hcomm
    have := QuaternionGroup.commutative_iff.mp
      ((Subgroup.topEquiv (G := QuaternionGroup 2)).surjective.isMulCommutative); omega
  let eQ := (QuaternionGroup.liftMulEquiv (n := 2) (by rw [hg₀_ord]) hy₁_sq hconj
    (hg₀_zpow.symm ▸ hy₁) hgen).symm
  have hmap : K'.map eQ.toMonoidHom = TauCeti.quaternionRotations 2 := Subgroup.eq_of_le_of_card_ge
    (by rw [← hg₀_zpow, MonoidHom.map_zpowers, Subgroup.zpowers_le]
        have hga : eQ (g₀ : QuaternionGroup 2) = QuaternionGroup.a 1 := eQ.symm.injective (by
          rw [MulEquiv.symm_apply_apply]; dsimp only [eQ]; rw [MulEquiv.symm_symm,
            QuaternionGroup.liftMulEquiv_apply, QuaternionGroup.liftHom_a_one])
        exact hga ▸ TauCeti.a_mem_quaternionRotations 1)
    (by rw [card_map _ _ eQ.injective, hK'card, QuaternionGroup.card_quaternionRotations])
  exact ⟨eQ, fun x ↦ hmap ▸ ⟨fun ⟨_, hy, hye⟩ ↦ eQ.injective hye ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩⟩
private lemma case_quaternion_iso {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) (ha3 : 3 ≤ (Nat.card G).factorization 2)
    (heH : Nonempty (H ≃* QuaternionGroup (2 ^ ((Nat.card G).factorization 2 - 2)))) :
    Nonempty (G ≃* ZModSemidirectQuaternion (ordCompl[2] (Nat.card G))
      (2 ^ ((Nat.card G).factorization 2 - 2))) := by
  let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G); obtain ⟨eH⟩ := heH
  obtain ⟨g₀, hg₀_ord, hg₀_zpow, hK'card⟩ := exists_gen_map_subgroupOf hC H eH
  have : IsCyclic (C.subgroupOf (H : Subgroup G)) := (subgroupOf_sylow_two_props hC H).1
  obtain ⟨eH', hrot⟩ : ∃ eH' : H ≃* QuaternionGroup (2 ^ (a - 2)),
      ∀ h : H, eH' h ∈ TauCeti.quaternionRotations (2 ^ (a - 2)) ↔ (h : G) ∈ C := by
    by_cases ha_eq : a = 3
    · have ha3' : (Nat.card G).factorization 2 = 3 := ha_eq
      let eK := Subgroup.equivMapOfInjective (C.subgroupOf (H : Subgroup G))
        eH.toMonoidHom eH.injective
      obtain ⟨eQ, heQ⟩ := quaternion_two_aut_of_card_four (by rw [ha3']; decide)
        ((C.subgroupOf (H : Subgroup G)).map eH.toMonoidHom)
        (isCyclic_of_surjective eK eK.surjective) (by rw [hK'card, ha3']; rfl)
      exact ⟨eH.trans eQ, fun h ↦ (heQ (eH h)).trans (map_mem_iff_mem C H eH h)⟩
    · have hg₀_mem : (g₀ : QuaternionGroup (2 ^ (a - 2))) ∈
          TauCeti.quaternionRotations (2 ^ (a - 2)) := by
        rcases h : (g₀ : QuaternionGroup (2 ^ (a - 2))) with i | i
        · exact TauCeti.a_mem_quaternionRotations i
        · have h4 : orderOf (g₀ : QuaternionGroup (2 ^ (a - 2))) = 4 := by
            rw [h, QuaternionGroup.orderOf_xa]
          have h8 : 8 ≤ 2 ^ (a - 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ a - 1)
          change orderOf (g₀ : QuaternionGroup (2 ^ (a - 2))) = 2 ^ (a - 1) at hg₀_ord; omega
      have hK'eq := eq_of_zpowers_card hg₀_zpow hg₀_mem (by
        rw [hK'card, QuaternionGroup.card_quaternionRotations, ← pow_succ',
          show a - 2 + 1 = a - 1 by omega])
      exact ⟨eH, fun h ↦ hK'eq ▸ map_mem_iff_mem C H eH h⟩
  refine mulEquivSemidirectOfAct hZ hC H eH' rfl (quatInvAction m (2 ^ (a - 2))) fun h ↦ ?_
  rcases hr : eH' h with i | i
  · exact ⟨fun _ ↦ quatInvAction_a m _ i,
      fun hnc ↦ absurd ((hrot h).mp (hr ▸ TauCeti.a_mem_quaternionRotations i)) hnc⟩
  · exact ⟨fun hhC ↦ absurd ((hrot h).mpr hhC)
      (hr ▸ TauCeti.xa_notMem_quaternionRotations i), fun _ ↦ quatInvAction_xa m _ i⟩
private lemma case_semidihedral_iso {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) (ha4 : 4 ≤ (Nat.card G).factorization 2)
    (heH : Nonempty (H ≃* SemidihedralGroup ((Nat.card G).factorization 2 - 4))) :
    let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
    Nonempty (G ≃* Multiplicative (ZMod m) ⋊[(zmodTwoInvAction m).comp rightHom]
        SemidihedralGroup (a - 4)) := by
  intro a m; obtain ⟨eH⟩ := heH
  obtain ⟨g₀, hg₀_ord, hg₀_zpow, hK'card⟩ := exists_gen_map_subgroupOf hC H eH
  let g₀S : SemidihedralGroup ((Nat.card G).factorization 2 - 4) := g₀.1
  let B := SplitMetacyclicGroup.baseSubgroup (2 ^ ((Nat.card G).factorization 2 - 4 + 3)) 2
    (SemidihedralGroup.scaleUnit ((Nat.card G).factorization 2 - 4))
    (SemidihedralGroup.scaleUnit_sq ((Nat.card G).factorization 2 - 4))
  have hg₀_mem : g₀S ∈ B := by
    rcases g₀S.right.eq_one_or_eq_ofAdd_one with hr | hr
    · exact hr
    · have h8 : 8 ≤ 2 ^ (a - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ a - 1)
      have heq : g₀S = ⟨ofAdd (toAdd g₀S.left), ofAdd 1⟩ :=
        SemidirectProduct.ext (ofAdd_toAdd _).symm hr
      change orderOf g₀S = 2 ^ (a - 1) at hg₀_ord
      rcases Nat.even_or_odd (toAdd g₀S.left).val with h | h
      · have ho := SemidihedralGroup.orderOf_coset_of_even _ h; rw [← heq] at ho; omega
      · have ho := SemidihedralGroup.orderOf_coset_of_odd _ h; rw [← heq] at ho; omega
  have hBcard : Nat.card B = 2 ^ ((Nat.card G).factorization 2 - 1) := by
    rw [Nat.card_congr (SplitMetacyclicGroup.baseSubgroupMulEquiv _ _ _ _).toEquiv,
      Nat.card_congr toAdd, Nat.card_zmod]; congr 1; omega
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hBcard]; positivity)
  have hK'eq : (C.subgroupOf (H : Subgroup G)).map eH.toMonoidHom = rightHom.ker := by
    rw [← SplitMetacyclicGroup.baseSubgroup_def]
    exact eq_of_zpowers_card hg₀_zpow hg₀_mem (by rw [hK'card]; exact hBcard.le)
  exact mulEquivSemidirect_of_map_eq_base hZ hC H eH hK'eq rfl
    ((zmodTwoInvAction m).comp rightHom) fun _ ↦ rfl
private lemma case_dihedral_iso {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hC : C.index = 2)
    (H : Sylow 2 G) (ha3 : 3 ≤ (Nat.card G).factorization 2)
    (heH : Nonempty (H ≃* DihedralGroup (2 ^ ((Nat.card G).factorization 2 - 1)))) :
    Nonempty (G ≃* DihedralGroup (ordCompl[2] (Nat.card G) *
      2 ^ ((Nat.card G).factorization 2 - 1))) := by
  let a := (Nat.card G).factorization 2; obtain ⟨eH⟩ := heH
  obtain ⟨g₀, hg₀_ord, hg₀_zpow, hK'card⟩ := exists_gen_map_subgroupOf hC H eH
  have hg₀_mem : (g₀ : DihedralGroup (2 ^ (a - 1))) ∈
      TauCeti.dihedralRotations (2 ^ (a - 1)) := by
    rcases h : (g₀ : DihedralGroup (2 ^ (a - 1))) with i | i
    · exact TauCeti.r_mem_dihedralRotations i
    · have h2 : orderOf (g₀ : DihedralGroup (2 ^ (a - 1))) = 2 := by
        rw [h, DihedralGroup.orderOf_sr]
      have h4 : 4 ≤ 2 ^ (a - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ a - 1)
      change orderOf (g₀ : DihedralGroup (2 ^ (a - 1))) = 2 ^ (a - 1) at hg₀_ord; omega
  have hK'eq := eq_of_zpowers_card hg₀_zpow hg₀_mem
    (by rw [hK'card, TauCeti.card_dihedralRotations])
  let k₀H : H := eH.symm (DihedralGroup.r 1); let s₀H : H := eH.symm (DihedralGroup.sr 0)
  exact dihedral_mulEquiv_of_inv_gen hZ hC ((map_mem_iff_mem C H eH k₀H).mp
      (by rw [hK'eq, MulEquiv.apply_symm_apply]; exact TauCeti.r_mem_dihedralRotations 1))
    (by rw [Subgroup.orderOf_coe, ← eH.orderOf_eq, MulEquiv.apply_symm_apply,
      DihedralGroup.orderOf_r_one])
    (fun hsC ↦ TauCeti.sr_notMem_dihedralRotations 0 <| by
      have hs' := (map_mem_iff_mem C H eH s₀H).mpr hsC
      rwa [hK'eq, MulEquiv.apply_symm_apply] at hs')
    (by
      have h : s₀H * s₀H = 1 := eH.injective (by simp [s₀H])
      simpa [Subgroup.coe_mul] using congrArg Subtype.val h)
    (by
      have h : s₀H * k₀H * s₀H⁻¹ = k₀H⁻¹ := eH.injective (by
        simp only [map_mul, map_inv, s₀H, k₀H, MulEquiv.apply_symm_apply]
        exact TauCeti.conj_eq_inv_of_notMem_dihedralRotations
          (TauCeti.sr_notMem_dihedralRotations 0) (TauCeti.r_mem_dihedralRotations 1))
      simpa [Subgroup.coe_mul, Subgroup.coe_inv] using congrArg Subtype.val h)

end Table3Realizations

section ClassificationAndUniqueness

/-- **Table 3 classification** (`Largesum.tex:415-445`): if $G$ is a finite group with
`NoCyclicSylowInCenter G`, $C \le G$ is cyclic of index $2$, and $H$ is a Sylow $2$-subgroup of $G$
of order $2^a$ with $m = |G|_{2'}$ odd, then $(G, H, a, m)$ falls into one of the six Table 3 types
with the corresponding canonical group isomorphism and exact formula for $\psi'(G)$. -/
theorem index_two_table3_cases {G : Type*} [Group G] [Finite G] (hZ : NoCyclicSylowInCenter G)
    {C : Subgroup G} [IsCyclic C] (hC : C.index = 2) (H : Sylow 2 G) :
    let a := (Nat.card G).factorization 2; let m := ordCompl[2] (Nat.card G)
    1 ≤ a ∧ Odd m ∧ 1 ≤ m ∧
    ((IsCyclic H ∧ 1 < m ∧ Nonempty (H ≃* Multiplicative (ZMod (2 ^ a))) ∧
      (∀ ha : 1 ≤ a, Nonempty (G ≃* SplitMetacyclicGroup m (2 ^ a) (invUnit m)
        (invUnit_pow_two_pow m ha))) ∧ (a = 1 → Nonempty (G ≃* DihedralGroup m)) ∧
      Group.normalizedElementOrderSum G = ((2 : ℚ) ^ (2 * a - 1) + 1) /
        ((2 : ℚ) ^ (2 * a + 1) + 1) + ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
        ((3 * (2 : ℚ) ^ (2 * a - 1)) / ((2 : ℚ) ^ (2 * a + 1) + 1))) ∨
    (2 ≤ a ∧ Nonempty (H ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1)))) ∧
      Nonempty (G ≃* Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup m) ∧
      (m = 1 → Nonempty (G ≃* Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2))) ∧
      Group.normalizedElementOrderSum G = ((2 : ℚ) ^ (2 * a - 1) + 1) /
        ((2 : ℚ) ^ (2 * a + 1) + 1) + ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
        (((2 : ℚ) ^ (2 * a - 1) + 4) / ((2 : ℚ) ^ (2 * a + 1) + 1))) ∨
    (4 ≤ a ∧ Nonempty (H ≃* ModularMaximalCyclicGroup 2 (a - 3)) ∧
      Nonempty (G ≃* Multiplicative (ZMod m) ⋊[(zmodTwoInvAction m).comp rightHom]
        ModularMaximalCyclicGroup 2 (a - 3)) ∧
      (m = 1 → Nonempty (G ≃* ModularMaximalCyclicGroup 2 (a - 3))) ∧
      (m = 3 → Nonempty (G ≃* C3SemidirectMod2 (a - 3))) ∧
      Group.normalizedElementOrderSum G = ((2 : ℚ) ^ (2 * a - 1) + 1) /
        ((2 : ℚ) ^ (2 * a + 1) + 1) + ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
        (((2 : ℚ) ^ (2 * a - 1) + 4) / ((2 : ℚ) ^ (2 * a + 1) + 1))) ∨
    (3 ≤ a ∧ Nonempty (H ≃* QuaternionGroup (2 ^ (a - 2))) ∧
      Nonempty (G ≃* ZModSemidirectQuaternion m (2 ^ (a - 2))) ∧
      (m = 1 → Nonempty (G ≃* QuaternionGroup (2 ^ (a - 2)))) ∧
      Group.normalizedElementOrderSum G = ((2 : ℚ) ^ (2 * a - 1) + 1) /
        ((2 : ℚ) ^ (2 * a + 1) + 1) + ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
        ((3 * (2 : ℚ) ^ (a + 1)) / ((2 : ℚ) ^ (2 * a + 1) + 1))) ∨
    (4 ≤ a ∧ Nonempty (H ≃* SemidihedralGroup (a - 4)) ∧
      Nonempty (G ≃* Multiplicative (ZMod m) ⋊[(zmodTwoInvAction m).comp rightHom]
        SemidihedralGroup (a - 4)) ∧ (m = 1 → Nonempty (G ≃* SemidihedralGroup (a - 4))) ∧
      Group.normalizedElementOrderSum G = ((2 : ℚ) ^ (2 * a - 1) + 1) /
        ((2 : ℚ) ^ (2 * a + 1) + 1) + ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
        ((9 * (2 : ℚ) ^ (a - 1)) / ((2 : ℚ) ^ (2 * a + 1) + 1))) ∨
    (3 ≤ a ∧ Nonempty (H ≃* DihedralGroup (2 ^ (a - 1))) ∧
      Nonempty (G ≃* DihedralGroup (m * 2 ^ (a - 1))) ∧
      (m = 1 → Nonempty (G ≃* DihedralGroup (2 ^ (a - 1)))) ∧
      Group.normalizedElementOrderSum G = ((2 : ℚ) ^ (2 * a - 1) + 1) /
        ((2 : ℚ) ^ (2 * a + 1) + 1) + ((m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)) *
        ((3 * (2 : ℚ) ^ a) / ((2 : ℚ) ^ (2 * a + 1) + 1)))) := by
  have ha := one_le_fact2 hC
  refine ⟨ha, odd_ordCompl2, Nat.ordCompl_pos 2 Nat.card_pos.ne', ?_⟩
  by_cases hHcyc : IsCyclic H
  · obtain ⟨hm1, heH, hiso, hdih⟩ := case_cyclic_iso hZ hC H
    refine Or.inl ⟨hHcyc, hm1, heH, hiso, hdih, table3_psiPrime_of_three_mul hZ hC H ?_⟩
    have hH3 : (3 : ℚ) * Nat.cyclicElementOrderSum (2 ^ (Nat.card G).factorization 2) =
        (2 : ℚ) ^ (2 * (Nat.card G).factorization 2 + 1) + 1 := by
      exact_mod_cast Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow _
    have hpow : (2 : ℚ) ^ (2 * (Nat.card G).factorization 2 + 1) =
        4 * (2 : ℚ) ^ (2 * (Nat.card G).factorization 2 - 1) := by
      rw [show 2 * (Nat.card G).factorization 2 + 1 =
        2 * (Nat.card G).factorization 2 - 1 + 2 by omega, pow_add]; ring
    rw [IsCyclic.elementOrderSum_eq H, sylow_two_card H]; linarith
  · have hK := subgroupOf_sylow_two_props hC H; have hKcyc := hK.1
    rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
        (sylow_two_card H) hHcyc hK.2.1 with
      he | ⟨ha4, he⟩ | ⟨ha3, he⟩ | ⟨ha3, he⟩ | ⟨ha4, he⟩
    · have ha2 := IsPGroup.two_le_of_card_two_pow_not_isCyclic (sylow_two_card H) hHcyc
      obtain ⟨eG⟩ := case_abelian_iso hZ hC H ha2 he
      exact Or.inr (Or.inl ⟨ha2, he, ⟨eG⟩, fun hm1 ↦ ⟨eG.trans ((MulEquiv.refl _).prodCongr
        (hm1 ▸ dihedralOneMulEquiv))⟩, table3_psiPrime_add_five hZ hC H
          (by rw [Monoid.elementOrderSum_congr he.some]
              exact Monoid.three_mul_elementOrderSum_zmod_two_prod_two_pow (by omega))⟩)
    · obtain ⟨⟨eG⟩, h3⟩ := case_modular_iso hZ hC H ha4 he
      exact Or.inr (Or.inr (Or.inl ⟨ha4, he, ⟨eG⟩,
        fun hm1 ↦ (mulEquiv_of_m_eq_one hm1 _).elim fun e1 ↦ ⟨eG.trans e1⟩, h3,
        table3_psiPrime_add_five hZ hC H (by
          rw [Monoid.elementOrderSum_congr he.some]
          exact ModularMaximalCyclicGroup.three_mul_elementOrderSum_two_sub_three ha4)⟩))
    · obtain ⟨eG⟩ := case_dihedral_iso hZ hC H ha3 he
      have hψ := table3_psiPrime_nat hZ hC H he.some
        (DihedralGroup.three_mul_elementOrderSum_two_pow (by omega))
      push_cast at hψ; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha3, he, ⟨eG⟩,
        fun hm1 ↦ ⟨by rwa [hm1, one_mul] at eG⟩, hψ⟩))))
    · obtain ⟨eG⟩ := case_quaternion_iso hZ hC H ha3 he
      have hψ := table3_psiPrime_nat hZ hC H he.some
        (QuaternionGroup.three_mul_elementOrderSum_two_pow (by omega))
      push_cast at hψ; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha3, he, ⟨eG⟩,
        fun hm1 ↦ (mulEquiv_of_m_eq_one hm1 _).elim fun e1 ↦ ⟨eG.trans e1⟩, hψ⟩)))
    · obtain ⟨eG⟩ := case_semidihedral_iso hZ hC H ha4 he
      have hψ := table3_psiPrime_nat hZ hC H he.some
        (SemidihedralGroup.three_mul_elementOrderSum_sub_four ha4)
      push_cast at hψ; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha4, he, ⟨eG⟩,
        fun hm1 ↦ (mulEquiv_of_m_eq_one hm1 _).elim fun e1 ↦ ⟨eG.trans e1⟩, hψ⟩))))

private lemma not_mulEquiv_of_isCyclic {A B : Type*} [Group A] [Group B] [IsCyclic A]
    (hB : ¬ IsCyclic B) : ¬ Nonempty (A ≃* B) :=
  fun ⟨e⟩ ↦ hB (isCyclic_of_surjective e e.surjective)
private lemma not_mulEquiv_of_isMulComm {A B : Type*} [Group A] [Group B] [IsMulCommutative A]
    (hB : ¬ IsMulCommutative B) : ¬ Nonempty (A ≃* B) :=
  fun ⟨e⟩ ↦ hB e.surjective.isMulCommutative

/-- For every $a$, the six Sylow $2$-group types appearing in Table 3 are pairwise non-isomorphic
under their respective Table 3 parameter restrictions (`Largesum.tex:415-445`). -/
theorem index_two_sylow_types_pairwise_nonisomorphic (a : ℕ) :
    (2 ≤ a → ¬ Nonempty (Multiplicative (ZMod (2 ^ a)) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1))))) ∧
    (4 ≤ a → ¬ Nonempty (Multiplicative (ZMod (2 ^ a)) ≃* ModularMaximalCyclicGroup 2 (a - 3))) ∧
    (3 ≤ a → ¬ Nonempty (Multiplicative (ZMod (2 ^ a)) ≃* QuaternionGroup (2 ^ (a - 2)))) ∧
    (4 ≤ a → ¬ Nonempty (Multiplicative (ZMod (2 ^ a)) ≃* SemidihedralGroup (a - 4))) ∧
    (3 ≤ a → ¬ Nonempty (Multiplicative (ZMod (2 ^ a)) ≃* DihedralGroup (2 ^ (a - 1)))) ∧
    (4 ≤ a → ¬ Nonempty ((Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1)))) ≃*
      ModularMaximalCyclicGroup 2 (a - 3))) ∧
    (3 ≤ a → ¬ Nonempty ((Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1)))) ≃*
      QuaternionGroup (2 ^ (a - 2)))) ∧
    (4 ≤ a → ¬ Nonempty ((Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1)))) ≃*
      SemidihedralGroup (a - 4))) ∧
    (3 ≤ a → ¬ Nonempty ((Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1)))) ≃*
      DihedralGroup (2 ^ (a - 1)))) ∧
    (4 ≤ a → ¬ Nonempty (ModularMaximalCyclicGroup 2 (a - 3) ≃* QuaternionGroup (2 ^ (a - 2)))) ∧
    (4 ≤ a → ¬ Nonempty (ModularMaximalCyclicGroup 2 (a - 3) ≃* SemidihedralGroup (a - 4))) ∧
    (4 ≤ a → ¬ Nonempty (ModularMaximalCyclicGroup 2 (a - 3) ≃* DihedralGroup (2 ^ (a - 1)))) ∧
    (4 ≤ a → ¬ Nonempty (QuaternionGroup (2 ^ (a - 2)) ≃* SemidihedralGroup (a - 4))) ∧
    (3 ≤ a → ¬ Nonempty (QuaternionGroup (2 ^ (a - 2)) ≃* DihedralGroup (2 ^ (a - 1)))) ∧
    (4 ≤ a → ¬ Nonempty (SemidihedralGroup (a - 4) ≃* DihedralGroup (2 ^ (a - 1)))) := by
  have hQnc : ∀ n, 3 ≤ n → ¬ IsMulCommutative (QuaternionGroup (2 ^ (n - 2))) := fun n hn hc ↦ by
    have := QuaternionGroup.commutative_iff.mp hc
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n - 2); omega
  refine ⟨fun h ↦ not_mulEquiv_of_isCyclic (IsPGroup.exists_isCyclic_index_eq_two_prod_two_pow
      h).2.1,
    fun h ↦ not_mulEquiv_of_isCyclic (IsPGroup.exists_isCyclic_index_eq_two_modular h).2.1,
    fun h ↦ not_mulEquiv_of_isCyclic (IsPGroup.exists_isCyclic_index_eq_two_quaternion h).2.1,
    fun h ↦ not_mulEquiv_of_isCyclic (IsPGroup.exists_isCyclic_index_eq_two_semidihedral h).2.1,
    fun h ↦ not_mulEquiv_of_isCyclic (IsPGroup.exists_isCyclic_index_eq_two_dihedral h).2.1,
    fun _ ↦ not_mulEquiv_of_isMulComm
      (ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_two (a - 3)),
    fun h ↦ not_mulEquiv_of_isMulComm (hQnc a h),
    fun _ ↦ not_mulEquiv_of_isMulComm (SemidihedralGroup.not_isMulCommutative (a - 4)),
    fun h ↦ not_mulEquiv_of_isMulComm (isMaximalClassPGroup_two_dihedralGroup_two_pow
      (by omega : 2 ≤ a - 1)).not_isMulCommutative,
    fun h ⟨e⟩ ↦ SemidihedralGroup.not_nonempty_mulEquiv_quaternion_modular (a - 4) ⟨by
      rw [show a - 3 = a - 4 + 1 by omega, show a - 2 = a - 4 + 2 by omega] at e; exact e.symm⟩,
    fun h ⟨e⟩ ↦ SemidihedralGroup.not_nonempty_mulEquiv_semidihedral_modular (a - 4)
      ⟨by rw [show a - 3 = a - 4 + 1 by omega] at e; exact e.symm⟩,
    fun h ⟨e⟩ ↦ SemidihedralGroup.not_nonempty_mulEquiv_dihedral_modular (a - 4) ⟨by
      rw [show a - 3 = a - 4 + 1 by omega, show a - 1 = a - 4 + 3 by omega] at e; exact e.symm⟩,
    fun h ⟨e⟩ ↦ SemidihedralGroup.not_nonempty_mulEquiv_quaternion_semidihedral (a - 4)
      ⟨by rw [show a - 2 = a - 4 + 2 by omega] at e; exact e⟩,
    fun h ↦ by
      rw [show 2 ^ (a - 1) = 2 * 2 ^ (a - 2) by rw [← pow_succ']; congr 1; omega]
      exact QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup (pow_ne_zero _ two_ne_zero),
    fun h ⟨e⟩ ↦ SemidihedralGroup.not_nonempty_mulEquiv_dihedral_semidihedral (a - 4)
      ⟨by rw [show a - 1 = a - 4 + 3 by omega] at e; exact e.symm⟩⟩

/-- **Isomorphism uniqueness** (`Largesum.tex:446-449`): in the setting of Section 5, the
parameters $m = |G|_{2'}$ and the isomorphism class of a Sylow $2$-subgroup $H$ uniquely
determine $G$ up to isomorphism. -/
theorem index_two_unique_up_to_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] (hZ₁ : NoCyclicSylowInCenter G₁) (hZ₂ : NoCyclicSylowInCenter G₂)
    {C₁ : Subgroup G₁} [IsCyclic C₁] (hC₁ : C₁.index = 2)
    {C₂ : Subgroup G₂} [IsCyclic C₂] (hC₂ : C₂.index = 2)
    (hcard : Nat.card G₁ = Nat.card G₂) (H₁ : Sylow 2 G₁) (H₂ : Sylow 2 G₂)
    (heH : Nonempty (H₁ ≃* H₂)) : Nonempty (G₁ ≃* G₂) := by
  obtain ⟨eH⟩ := heH
  have ha_eq : (Nat.card G₁).factorization 2 = (Nat.card G₂).factorization 2 := by rw [hcard]
  have hm_eq : ordCompl[2] (Nat.card G₁) = ordCompl[2] (Nat.card G₂) := by rw [hcard]
  have split_eq : ∀ {m₁ m₂ d₁ d₂ : ℕ} (hm : m₁ = m₂) (hd : d₁ = d₂) h₁ h₂, Nonempty
      (SplitMetacyclicGroup m₁ d₁ (invUnit m₁) h₁ ≃* SplitMetacyclicGroup m₂ d₂ (invUnit m₂) h₂) :=
    fun hm hd _ _ ↦ by subst hm hd; exact ⟨MulEquiv.refl _⟩
  rcases index_two_table3_cases hZ₁ hC₁ H₁ with ⟨ha1, _, _, ⟨_, _, _, hiso1, _, _⟩ |
      ⟨ha2, ⟨e1⟩, ⟨g1⟩, _⟩ | ⟨ha4, ⟨e1⟩, ⟨g1⟩, _⟩ | ⟨ha3, ⟨e1⟩, ⟨g1⟩, _⟩ |
      ⟨ha4, ⟨e1⟩, ⟨g1⟩, _⟩ | ⟨ha3, ⟨e1⟩, ⟨g1⟩, _⟩⟩
  · have : IsCyclic H₂ := isCyclic_of_surjective eH eH.surjective
    obtain ⟨e1⟩ := hiso1 ha1; obtain ⟨_, _, hiso2, _⟩ := case_cyclic_iso hZ₂ hC₂ H₂
    obtain ⟨e2⟩ := hiso2 (one_le_fact2 hC₂)
    obtain ⟨eS⟩ := split_eq hm_eq (congrArg (2 ^ ·) ha_eq) _ _
    exact ⟨(e1.trans eS).trans e2.symm⟩
  · obtain ⟨g2⟩ := case_abelian_iso hZ₂ hC₂ H₂ (ha_eq ▸ ha2) ⟨ha_eq ▸ eH.symm.trans e1⟩
    rw [← hm_eq, ← ha_eq] at g2; exact ⟨g1.trans g2.symm⟩
  · obtain ⟨⟨g2⟩, _⟩ := case_modular_iso hZ₂ hC₂ H₂ (ha_eq ▸ ha4) ⟨ha_eq ▸ eH.symm.trans e1⟩
    rw [← hm_eq, ← ha_eq] at g2; exact ⟨g1.trans g2.symm⟩
  · obtain ⟨g2⟩ := case_quaternion_iso hZ₂ hC₂ H₂ (ha_eq ▸ ha3) ⟨ha_eq ▸ eH.symm.trans e1⟩
    rw [← hm_eq, ← ha_eq] at g2; exact ⟨g1.trans g2.symm⟩
  · obtain ⟨g2⟩ := case_semidihedral_iso hZ₂ hC₂ H₂ (ha_eq ▸ ha4) ⟨ha_eq ▸ eH.symm.trans e1⟩
    rw [← hm_eq, ← ha_eq] at g2; exact ⟨g1.trans g2.symm⟩
  · obtain ⟨g2⟩ := case_dihedral_iso hZ₂ hC₂ H₂ (ha_eq ▸ ha3) ⟨ha_eq ▸ eH.symm.trans e1⟩
    rw [← hm_eq, ← ha_eq] at g2; exact ⟨g1.trans g2.symm⟩

end ClassificationAndUniqueness

end Papers.arxiv_2610_27846
