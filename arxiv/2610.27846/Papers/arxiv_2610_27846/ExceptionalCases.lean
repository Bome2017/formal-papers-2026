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

public import Papers.arxiv_2610_27846.Preliminaries

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.OddCyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.ExponentPrime

/-!
# Exceptional Cases (ii)--(iv) for `arXiv:2610.27846`

Formalizes Lemmas 4, 5, and 6 (Section 5, cases (ii)--(iv)) of Pálfy--Simonyi,
"Finite groups with large sum of element orders compared to cyclic groups" (`arXiv:2610.27846`):
non-cyclic $3$-groups with a cyclic maximal subgroup (`lemma4_noncyclic_three_group`),
$\{2, 3\}$-groups with minimum cyclic-subgroup index $3$ and no cyclic Sylow subgroup in $Z(G)$
(`lemma5_index_three_two_three`), and $2$-groups with no cyclic subgroup of index $2$
(`lemma6_two_group_no_index_two`).

## Main declarations

* `Papers.arxiv_2610_27846.lemma4_noncyclic_three_group`: Lemma 4.
* `Papers.arxiv_2610_27846.lemma5_index_three_two_three`: Lemma 5.
* `Papers.arxiv_2610_27846.lemma6_two_group_no_index_two`: Lemma 6.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 475--487: `lemma4_noncyclic_three_group`.
* Lines 489--520: `lemma5_index_three_two_three` (omitting unused
  $\psi'(G) \ge 1/3$, strictly generalizing the source statement).
* Lines 522--542: `lemma6_two_group_no_index_two` (with `[Nontrivial G]` per
  the standing $n > 1$ convention at `Largesum.tex:43`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27846

section Helpers

private lemma sylow_card_of_mul {G : Type*} [Group G] [Finite G] {p q a b : ℕ}
    [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) (hcard : Nat.card G = p ^ a * q ^ b)
    (P : Sylow p G) : Nat.card (P : Subgroup G) = p ^ a := by
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ q ^ b :=
    fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero), Finsupp.add_apply, hp.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd hnd]; simp

private lemma card_map_hom {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (K : Subgroup G) : Nat.card (K.map f) = Nat.card K :=
  Nat.card_congr (Subgroup.equivMapOfInjective K f hf).symm.toEquiv

private lemma card_subgroupOf {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv

private lemma card_of_idx {G : Type*} [Group G] {K : Subgroup G} {c d : ℕ}
    (hd : 0 < d) (hidx : K.index = d) (hG : Nat.card G = c * d) : Nat.card K = c := by
  have hm := K.card_mul_index; rw [hidx, hG] at hm; exact Nat.mul_right_cancel hd hm

private lemma sub_idx_of_card {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    {c d : ℕ} (hc : 0 < c) (hH : Nat.card H = c) (hK : Nat.card K = c * d) :
    (H.subgroupOf K).index = d := by
  have hm := (H.subgroupOf K).card_mul_index
  rw [card_subgroupOf hHK, hH, hK] at hm; exact Nat.mul_left_cancel hc hm

private lemma isCyclic_subgroupOf {G : Type*} [Group G] {H K : Subgroup G}
    (hH : IsCyclic H) (hHK : H ≤ K) : IsCyclic (H.subgroupOf K) :=
  isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hHK).symm
    (Subgroup.subgroupOfEquivOfLe hHK).symm.surjective

private lemma isMulComm_of_ker_center_idx_prime {G : Type*} [Group G]
    {K : Subgroup G} [K.Normal] (hKZ : K ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime)
    (hidx : K.index = p) : IsMulCommutative G :=
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (G ⧸ K) := isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hidx])
  MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' K)
    (by rwa [QuotientGroup.ker_mk'])

private def conjAutHom {G : Type*} [Group G] (K : Subgroup G) (hK : K.Normal) : G →* MulAut K where
  toFun g := ⟨⟨fun x ↦ ⟨g * x.1 * g⁻¹, hK.conj_mem x.1 x.2 g⟩,
    fun x ↦ ⟨g⁻¹ * x.1 * g, by simpa using hK.conj_mem x.1 x.2 g⁻¹⟩,
    fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩,
    fun _ _ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group)⟩
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by dsimp; group)
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext (by dsimp; group)

private lemma elementOrderSum_ite {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [DecidablePred (· ∈ K)] :
    Monoid.elementOrderSum K = ∑ g : G, if g ∈ K then orderOf g else 0 := by
  let _ := Fintype.ofFinite K; rw [Monoid.elementOrderSum_eq_sum, ← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ ↦ (x : G))
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ (Subgroup.orderOf_coe x).symm)

end Helpers

section Lemma4

private lemma modular_three_orderOf_eq {k : ℕ} (g : ModularMaximalCyclicGroup 3 k) :
    orderOf g = orderOf (g.left, g.right) := by
  have hpow3 : g ^ 3 = SemidirectProduct.inl (g.left ^ 3) := by
    rw [ModularMaximalCyclicGroup.pow_of_odd (by decide : Odd 3) g]; congr 1
    exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  rw [orderOf_eq_orderOf_iff]; intro m
  by_cases hy : g.right = 1
  · have hg : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hy
    conv_lhs => rw [hg]
    rw [← map_pow, map_eq_one_iff _ SemidirectProduct.inl_injective, Prod.pow_mk, Prod.mk_eq_one,
      hy, one_pow]; simp
  · have hy3 : g.right ^ 3 = 1 := Multiplicative.toAdd.injective
      (by rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self 3, zero_mul])
    have hy_ord : orderOf g.right = 3 := orderOf_eq_prime hy3 hy
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have hrm : g.right ^ m = 1 := by
        have h1 := congrArg SemidirectProduct.rightHom hm; rwa [map_pow, map_one] at h1
      obtain ⟨r, rfl⟩ := hy_ord ▸ orderOf_dvd_of_pow_eq_one hrm
      rw [pow_mul, hpow3, ← map_pow, map_eq_one_iff _ SemidirectProduct.inl_injective] at hm
      exact Prod.ext (by simpa [pow_mul] using hm) hrm
    · obtain ⟨r, rfl⟩ := hy_ord ▸ orderOf_dvd_of_pow_eq_one (congrArg Prod.snd hm)
      have hl : g.left ^ (3 * r) = 1 := congrArg Prod.fst hm
      rw [pow_mul, hpow3, ← map_pow, ← pow_mul, hl, map_one]

private lemma elementOrderSum_modular_three (k : ℕ) :
    Monoid.elementOrderSum (ModularMaximalCyclicGroup 3 k) =
      Monoid.elementOrderSum (Multiplicative (ZMod (3 ^ (k + 2))) × Multiplicative (ZMod 3)) := by
  let _ := Fintype.ofFinite (ModularMaximalCyclicGroup 3 k)
  let e : ModularMaximalCyclicGroup 3 k ≃
      Multiplicative (ZMod (3 ^ (k + 2))) × Multiplicative (ZMod 3) :=
    ⟨fun g ↦ (g.left, g.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have : NeZero (3 ^ (k + 2)) := ⟨pow_ne_zero _ (by decide)⟩; have : NeZero 3 := ⟨by decide⟩
  rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
  exact Fintype.sum_equiv e _ _ modular_three_orderOf_eq

/-- **Lemma 4** (`\label{Lii}`, `Largesum.tex:482-487`): every non-cyclic finite $3$-group $G$ of
order $3^b$ containing a cyclic subgroup of index $3$ satisfies
$\psi'(G) = \frac{1}{3} + \frac{14}{3 \psi(3^b)} > \frac{1}{3}$ and is isomorphic either to
$C_{3^{b-1}} \times C_3$ ($b \ge 2$) or to $M_{3^b}$ ($b \ge 3$). -/
theorem lemma4_noncyclic_three_group {G : Type*} [Group G] {b : ℕ}
    (hcard : Nat.card G = 3 ^ b) (hnc : ¬ IsCyclic G)
    (hmax : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 3) :
    Group.normalizedElementOrderSum G =
      1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) ∧
    1 / 3 < Group.normalizedElementOrderSum G ∧
    ((b = 2 ∧ Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
      (3 ≤ b ∧
        (Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3)) ∨
          Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))))) := by
  have hb2 := IsPGroup.two_le_of_card_prime_pow_not_isCyclic Nat.prime_three hcard hnc
  obtain ⟨_, _, hCidx⟩ := hmax
  have hval_prod := lemma2_normalized_zmod_prime_pow_prod_prime Nat.prime_three hb2
  norm_num at hval_prod
  have hpos : (0 : ℚ) < Nat.cyclicElementOrderSum (3 ^ b) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) b))
  have hgt : 1 / 3 < 1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
    linarith [div_pos (by norm_num : (0 : ℚ) < 1) hpos]
  rcases IsPGroup.nonempty_mulEquiv_of_card_odd_prime_pow_of_index_eq
      Nat.prime_three (by decide) hcard hnc hCidx with h1 | ⟨hb3, ⟨e⟩⟩
  · obtain ⟨e⟩ := h1; let e' := e.trans MulEquiv.prodComm
    have hpsi : Group.normalizedElementOrderSum G =
        1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
      rw [Group.normalizedElementOrderSum_congr e', hval_prod, one_div]; ring
    refine ⟨hpsi, hpsi ▸ hgt, ?_⟩
    rcases eq_or_lt_of_le hb2 with rfl | hb3'
    · exact Or.inl ⟨rfl, ⟨e'⟩⟩
    · exact Or.inr ⟨hb3', Or.inl ⟨e'⟩⟩
  · have hmod_card : Nat.card (ModularMaximalCyclicGroup 3 (b - 3)) =
        Nat.card (Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3)) := by
      have : NeZero (3 ^ (b - 1)) := ⟨pow_ne_zero _ (by decide)⟩; have : NeZero 3 := ⟨by decide⟩
      rw [ModularMaximalCyclicGroup.nat_card, Nat.card_prod]
      simp_rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rw [← pow_succ]; congr 1; omega
    have hpsi : Group.normalizedElementOrderSum G =
        1 / 3 + (14 / 3) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
      rw [Group.normalizedElementOrderSum_congr e, Group.normalizedElementOrderSum_def,
        hmod_card, elementOrderSum_modular_three (b - 3), show b - 3 + 2 = b - 1 by omega,
        ← Group.normalizedElementOrderSum_def, hval_prod, one_div]; ring
    exact ⟨hpsi, hpsi ▸ hgt, Or.inr ⟨hb3, Or.inr ⟨e⟩⟩⟩

end Lemma4

section Lemma5

private lemma multiset_sum_le_three {m : Multiset ℕ} (hsum : m.sum ≤ 3) (hge : ∀ a ∈ m, 2 ≤ a) :
    m = 0 ∨ m = {2} ∨ m = {3} := by
  induction m using Quotient.inductionOn with
  | h l => match l with
    | [] => exact Or.inl rfl
    | [a] => have := hge a (by simp); have : a ≤ 3 := by simpa using hsum
             rcases (by omega : a = 2 ∨ a = 3) with rfl | rfl <;>
               [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    | a :: b :: _ =>
      have := hge a (by simp); have := hge b (by simp)
      have : a + b ≤ 3 := le_trans (by simp) hsum; omega

private lemma perm_fin_three_trichotomy (σ : Equiv.Perm (Fin 3)) (hσ : σ ≠ 1) :
    (Equiv.Perm.sign σ = 1 ∧ ∀ i : Fin 3, σ i ≠ i) ∨
      (Equiv.Perm.sign σ ≠ 1 ∧ ∃! i : Fin 3, σ i = i) := by
  rcases multiset_sum_le_three (by simpa using σ.sum_cycleType_le)
      fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha with hct | hct | hct
  · exact absurd (Equiv.Perm.cycleType_eq_zero.mp hct) hσ
  · have hsign : Equiv.Perm.sign σ ≠ 1 := by rw [Equiv.Perm.sign_of_cycleType, hct]; decide
    have hsupp : σ.support.card = 2 := by rw [← σ.sum_cycleType, hct]; decide
    have hc : (Finset.univ.filter fun i : Fin 3 ↦ σ i = i).card = 1 := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : Fin 3 ↦ σ i = i)
      have hflt : (Finset.univ.filter fun i : Fin 3 ↦ ¬ σ i = i) = σ.support := by ext; simp
      rw [hflt, hsupp, Finset.card_fin] at hadd; omega
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hc
    have hi : σ i = i := (Finset.mem_filter.mp (hi_eq ▸ Finset.mem_singleton_self i :
      i ∈ Finset.univ.filter (fun k : Fin 3 ↦ σ k = k))).2
    exact Or.inr ⟨hsign, i, hi, fun j hj ↦ Finset.mem_singleton.mp
      (hi_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  · have hsign : Equiv.Perm.sign σ = 1 := by rw [Equiv.Perm.sign_of_cycleType, hct]; decide
    have hsupp : σ.support = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [← σ.sum_cycleType, hct]; decide)
    exact Or.inl ⟨hsign, fun i ↦ Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ i)⟩

private lemma sylow2_action_props {G : Type*} [Group G] [Finite G]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcard : Nat.card G = 2 ^ a * 3 ^ b)
    (hZ : NoCyclicSylowInCenter G) {C : Subgroup G} [IsCyclic C] (hCidx : C.index = 3)
    (R_syl : Sylow 2 G) (hRC : (R_syl : Subgroup G) ≤ C) :
    Subgroup.normalizer (R_syl : Set G) = C ∧
      ∃ eS : Sylow 2 G ≃ Fin 3,
        let φ := (eS.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 2 G))
        φ.ker ≤ C ∧ φ.ker ≤ Subgroup.center G ∧ Function.Surjective φ ∧
          Nat.card φ.ker = 2 ^ (a - 1) * 3 ^ (b - 1) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [noCyclicSylowInCenter_iff] at hZ
  have hRcyc : IsCyclic (R_syl : Subgroup G) := Subgroup.isCyclic_of_le hRC
  have hRcard : Nat.card (R_syl : Subgroup G) = 2 ^ a :=
    sylow_card_of_mul Nat.prime_three (by decide) hcard R_syl
  have hcommC : ∀ c₁ c₂ : G, c₁ ∈ C → c₂ ∈ C → c₁ * c₂ = c₂ * c₁ := fun c₁ c₂ h1 h2 ↦
    let _ := IsCyclic.commGroup (α := C); congrArg Subtype.val (mul_comm (⟨c₁, h1⟩ : C) ⟨c₂, h2⟩)
  have hR_notNorm : ¬ (R_syl : Subgroup G).Normal := fun hnorm ↦ by
    let conjR := conjAutHom (R_syl : Subgroup G) hnorm
    have hC_ker : C ≤ conjR.ker := fun c hc ↦ MonoidHom.mem_ker.mpr <| MulEquiv.ext fun x ↦
      Subtype.ext (by change c * x.1 * c⁻¹ = x.1; rw [hcommC c x.1 hc (hRC x.2)]; group)
    have hdvd_aut : conjR.ker.index ∣ 2 ^ (a - 1) := by
      have haut : Nat.card (MulAut (R_syl : Subgroup G)) = 2 ^ (a - 1) := by
        rw [IsCyclic.card_mulAut, hRcard, Nat.totient_prime_pow Nat.prime_two ha]; simp
      rw [← haut, Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card conjR.range
    have hker_top : conjR.ker = ⊤ := Subgroup.index_eq_one.mp <|
      ((Nat.dvd_prime Nat.prime_three).mp (hCidx ▸ Subgroup.index_dvd_of_le hC_ker)).resolve_right
        fun h3 ↦ absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (h3 ▸ hdvd_aut)) (by decide)
    exact hZ 2 Nat.prime_two (hcard ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) R_syl
      hRcyc fun x hx ↦ Subgroup.mem_center_iff.mpr fun g ↦
        (eq_mul_inv_iff_mul_eq.mp (congrArg Subtype.val (DFunLike.congr_fun
          (MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top g))
          (⟨x, hx⟩ : (R_syl : Subgroup G)))).symm).symm
  have hC_le_norm : C ≤ Subgroup.normalizer (R_syl : Set G) :=
    le_trans (fun c hc x hx ↦ (hcommC c x hc (hRC hx)).symm) (Subgroup.centralizer_le_normalizer _)
  have hcoat : IsCoatom C := Subgroup.isCoatom_of_index_prime (hCidx.symm ▸ Nat.prime_three)
  have hnorm_eq : Subgroup.normalizer (R_syl : Set G) = C :=
    (hcoat.le_iff.mp hC_le_norm).resolve_left fun h ↦
      hR_notNorm (Subgroup.normalizer_eq_top_iff.mp h)
  obtain ⟨eS⟩ : Nonempty (Sylow 2 G ≃ Fin 3) :=
    ⟨Finite.equivFinOfCardEq (by rw [Sylow.card_eq_index_normalizer R_syl, hnorm_eq, hCidx])⟩
  let φ := (eS.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 2 G))
  have hker_fix : ∀ x ∈ φ.ker, ∀ Q : Sylow 2 G, x • Q = Q := fun x hx Q ↦ by
    simpa [φ] using congrArg (fun σ : Equiv.Perm (Fin 3) ↦ eS.symm (σ (eS Q)))
      (MonoidHom.mem_ker.mp hx)
  have hker_le_C : φ.ker ≤ C := fun x hx ↦
    hnorm_eq ▸ Sylow.smul_eq_iff_mem_normalizer.mp (hker_fix x hx R_syl)
  have hker_le_Z : φ.ker ≤ Subgroup.center G := by
    let H := Subgroup.centralizer (φ.ker : Set G)
    have hconj_le : ∀ g : G, C.map (MulAut.conj g).toMonoidHom ≤ H := fun g _ ⟨c, hc, hcg⟩ ↦
      Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
        have hmemC : g⁻¹ * n * g ∈ C := hnorm_eq ▸ Sylow.smul_eq_iff_mem_normalizer.mp (by
          rw [mul_smul, mul_smul, hker_fix n hn (g • R_syl), inv_smul_smul])
        rw [← hcg, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        calc n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
          _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [hcommC c _ hc hmemC]
          _ = g * c * g⁻¹ * n := by group
    have hH_top : H = ⊤ := (hcoat.le_iff.mp (fun c hc ↦ hconj_le 1 ⟨c, hc, by simp⟩)).resolve_right
      fun hHC ↦ hR_notNorm ⟨fun r hr g ↦ by
        have hCnorm : C.Normal := ⟨fun c hc g' ↦ hHC ▸ hconj_le g' (Subgroup.mem_map_of_mem _ hc)⟩
        let R' := (R_syl : Subgroup G).map (MulAut.conj g).toMonoidHom
        have hR'C : R' ≤ C := fun _ ⟨x, hx, h⟩ ↦ h ▸ hCnorm.conj_mem x (hRC hx) g
        have hsub : R'.subgroupOf C = (R_syl : Subgroup G).subgroupOf C := by
          rw [IsCyclic.subgroup_eq_iff_card_eq, card_subgroupOf hR'C, card_subgroupOf hRC,
            card_map_hom _ (MulAut.conj g).injective _]
        have hmap := congrArg (Subgroup.map C.subtype) hsub
        rw [Subgroup.map_subgroupOf_eq_of_le hR'C, Subgroup.map_subgroupOf_eq_of_le hRC] at hmap
        exact hmap ▸ Subgroup.mem_map_of_mem _ hr⟩
    exact fun n hn ↦ Subgroup.mem_center_iff.mpr fun g ↦
      ((hH_top ▸ Subgroup.mem_top g : g ∈ H) n hn).symm
  have hperm6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    have hdvd3 : 3 ∣ Nat.card φ.range := by
      have hd := Subgroup.index_dvd_of_le hker_le_C; rwa [hCidx, Subgroup.index_ker] at hd
    have hdvd2 : 2 ∣ Nat.card φ.range := by
      obtain ⟨r, hrR, hr_nker⟩ := IsConcreteLE.not_le_iff_exists.mp fun hle ↦
        hZ 2 Nat.prime_two (hcard ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) R_syl
          hRcyc (hle.trans hker_le_Z)
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((orderOf_map_dvd φ r).trans
        (hRcard ▸ Subgroup.orderOf_dvd_natCard (R_syl : Subgroup G) hrR))
      have hk0 : k ≠ 0 := fun h0 ↦
        hr_nker <| MonoidHom.mem_ker.mpr <| orderOf_eq_one_iff.mp (by rw [hk, h0, pow_zero])
      exact (hk ▸ dvd_pow_self 2 hk0).trans
        (Subgroup.orderOf_coe (⟨φ r, r, rfl⟩ : φ.range) ▸ orderOf_dvd_natCard _)
    have hdvd6 : Nat.card φ.range ∣ 6 := hperm6 ▸ Subgroup.card_subgroup_dvd_card φ.range
    exact Subgroup.eq_top_of_card_eq φ.range (hperm6.symm ▸ Nat.dvd_antisymm hdvd6
      ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hdvd2 hdvd3))
  have hker_card : Nat.card φ.ker = 2 ^ (a - 1) * 3 ^ (b - 1) :=
    card_of_idx (by decide : 0 < 6)
      (by rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, hperm6])
      (by rw [hcard, show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ', Nat.sub_add_cancel ha],
        show 3 ^ b = 3 * 3 ^ (b - 1) by rw [← pow_succ', Nat.sub_add_cancel hb]]; ring)
  exact ⟨hnorm_eq, eS, hker_le_C, hker_le_Z, hsurj, hker_card⟩

private lemma lemma5_sum_rel {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} {R_syl : Sylow 2 G} (hnorm_eq : Subgroup.normalizer (R_syl : Set G) = C)
    (eS : Sylow 2 G ≃ Fin 3) :
    let φ := (eS.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 2 G))
    Monoid.elementOrderSum G + 3 * Monoid.elementOrderSum φ.ker =
      Monoid.elementOrderSum ((alternatingGroup (Fin 3)).comap φ) +
        3 * Monoid.elementOrderSum C := by
  classical
  let _ := Fintype.ofFinite G
  let φ := (eS.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 2 G))
  let C_sub (i : Fin 3) : Subgroup G :=
    { carrier := {g | φ g i = i}, one_mem' := by simp
      mul_mem' := fun {u v} hu hv ↦ by
        change φ (u * v) i = i; rw [map_mul, Equiv.Perm.mul_apply, hv, hu]
      inv_mem' := fun {u} hu ↦ by
        change φ u⁻¹ i = i; rw [map_inv]; conv_lhs => rw [← hu]; exact (φ u).symm_apply_apply i }
  have hC_conj : ∀ i : Fin 3, Nonempty (C_sub i ≃* C) := fun i ↦ by
    obtain ⟨x, hx⟩ : eS.symm i ∈ MulAction.orbit G R_syl := by rw [Sylow.orbit_eq_top]; trivial
    have hconj : C_sub i = C.map (MulAut.conj x).toMonoidHom := by
      ext g
      have h1 : g ∈ C_sub i ↔ g • eS.symm i = eS.symm i := by
        change (eS.permCongrHom (MulAction.toPermHom G (Sylow 2 G) g)) i = i ↔ _
        rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, MulAction.toPermHom_apply,
          MulAction.toPerm_apply]
        exact ⟨fun h ↦ by simpa using congrArg eS.symm h, fun h ↦ by simp [h]⟩
      rw [h1, ← hnorm_eq, Subgroup.mem_map]
      simp only [← Sylow.smul_eq_iff_mem_normalizer, ← hx, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      exact ⟨fun hg ↦ ⟨x⁻¹ * g * x, by rw [mul_smul, mul_smul, hg, inv_smul_smul], by group⟩,
        fun ⟨c, hc, hcg⟩ ↦ by rw [← hcg, mul_smul, mul_smul, inv_smul_smul, hc]⟩
    exact ⟨(MulEquiv.subgroupCongr hconj).trans
      (Subgroup.equivMapOfInjective C _ (MulAut.conj x).injective).symm⟩
  have hCsum : ∑ i : Fin 3, Monoid.elementOrderSum (C_sub i) = 3 * Monoid.elementOrderSum C := by
    simp_rw [fun i ↦ let ⟨e⟩ := hC_conj i; Monoid.elementOrderSum_congr e]; simp
  dsimp only
  rw [← hCsum, Monoid.elementOrderSum_eq_sum G, elementOrderSum_ite φ.ker,
    elementOrderSum_ite ((alternatingGroup (Fin 3)).comap φ)]
  have hCi_ite : (∑ i : Fin 3, Monoid.elementOrderSum (C_sub i)) =
      ∑ i : Fin 3, ∑ g : G, if g ∈ C_sub i then orderOf g else 0 :=
    Finset.sum_congr rfl fun i _ ↦ elementOrderSum_ite (C_sub i)
  rw [hCi_ite, Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
      (t := (Finset.univ : Finset G)), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hgN : g ∈ φ.ker
  · have hA : g ∈ (alternatingGroup (Fin 3)).comap φ := by
      change φ g ∈ alternatingGroup (Fin 3); rw [MonoidHom.mem_ker.mp hgN]; exact Subgroup.one_mem _
    have hCi : ∀ i, g ∈ C_sub i := fun i ↦ by change φ g i = i; rw [MonoidHom.mem_ker.mp hgN]; rfl
    simp only [hgN, ↓reduceIte, hA, hCi, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  · rcases perm_fin_three_trichotomy (φ g) (fun h1 ↦ hgN (MonoidHom.mem_ker.mpr h1)) with
      ⟨hs, hno⟩ | ⟨hns, ⟨i, hi, hu⟩⟩
    · have hA : g ∈ (alternatingGroup (Fin 3)).comap φ := Equiv.Perm.mem_alternatingGroup.mpr hs
      have hCi : ∀ i, g ∉ C_sub i := fun i h ↦ hno i h
      simp [hgN, hA, hCi]
    · have hA : g ∉ (alternatingGroup (Fin 3)).comap φ :=
        fun h ↦ hns (Equiv.Perm.mem_alternatingGroup.mp h)
      have hi' : ∀ i', g ∈ C_sub i' ↔ i' = i := fun i' ↦ ⟨hu i', fun h ↦ h ▸ hi⟩
      simp [hgN, hA, hi']

private lemma lemma5_semidirect_split {G : Type*} [Group G] [Finite G] {a b : ℕ}
    (ha : 1 ≤ a) (hb1 : 1 ≤ b) (hcard : Nat.card G = 2 ^ a * 3 ^ b)
    (hZ : NoCyclicSylowInCenter G) {P N₃ C : Subgroup G} [IsCyclic C]
    (R_syl : Sylow 2 G) (hRC : (R_syl : Subgroup G) ≤ C)
    (hnorm_eq : Subgroup.normalizer (R_syl : Set G) = C)
    (hRcard : Nat.card (R_syl : Subgroup G) = 2 ^ a) (φ : G →* Equiv.Perm (Fin 3))
    (hNZ : φ.ker ≤ Subgroup.center G) (hNC : φ.ker ≤ C) (hPnorm : P.Normal)
    (hPcard : Nat.card P = 3 ^ b) (hPcomm : IsMulCommutative P) (hN₃N : N₃ ≤ φ.ker)
    (hN₃_le_P : N₃ ≤ P) (hN₃_card : Nat.card N₃ = 3 ^ (b - 1)) (hPC_eq : P ⊓ C = N₃) :
    Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
      SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)) := by
  let R : Subgroup G := (R_syl : Subgroup G)
  have hperm6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hN₃_cyc : IsCyclic N₃ := Subgroup.isCyclic_of_le (hN₃N.trans hNC)
  obtain ⟨r₀, hr₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (Subgroup.isCyclic_of_le hRC)
  let r : G := r₀.1; have hrR : r ∈ R := r₀.2
  have hR_zp : R = Subgroup.zpowers r := Subgroup.eq_of_le_of_card_ge (fun x hx ↦ by
    have htop := Subgroup.eq_top_of_card_eq (Subgroup.zpowers r₀) (by rw [Nat.card_zpowers, hr₀])
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : R))
    exact ⟨k, congrArg Subtype.val hk⟩) (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hr₀])
  have hr_ord : orderOf r = 2 ^ a := by rw [Subgroup.orderOf_coe, hr₀, hRcard]
  have hr_sq_N : r ^ 2 ∈ φ.ker := by
    have hnot1 : r ∉ φ.ker := fun hrN ↦
      (noCyclicSylowInCenter_iff G).mp hZ 2 Nat.prime_two
        (hcard ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) R_syl
        (Subgroup.isCyclic_of_le hRC) ((hR_zp ▸ Subgroup.zpowers_le.mpr hrN).trans hNZ)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hr_ord ▸ orderOf_map_dvd φ r)
    have hk0 : k ≠ 0 := fun h0 ↦
      hnot1 <| MonoidHom.mem_ker.mpr <| orderOf_eq_one_iff.mp (by rw [hk, h0, pow_zero])
    have hd6 : orderOf (φ r) ∣ 6 := hperm6 ▸ orderOf_dvd_natCard (φ r)
    rw [hk] at hd6
    have hord2 : orderOf (φ r) = 2 := by
      rw [hk]; exact Nat.dvd_antisymm
        (((by decide : Nat.Coprime 2 3).pow_left k).dvd_of_dvd_mul_right hd6) (dvd_pow_self 2 hk0)
    exact MonoidHom.mem_ker.mpr (by rw [map_pow, ← hord2, pow_orderOf_eq_one])
  let σ : MulAut P := conjAutHom P hPnorm r
  have hσ_sq : ∀ x : P, σ (σ x) = x := fun x ↦ Subtype.ext <| by
    have hcomm := (Subgroup.mem_center_iff.mp (hNZ hr_sq_N) x.1).symm
    change r * (r * x.1 * r⁻¹) * r⁻¹ = x.1
    calc r * (r * x.1 * r⁻¹) * r⁻¹ = (r ^ 2) * x.1 * (r ^ 2)⁻¹ := by rw [sq]; group
      _ = x.1 := by rw [hcomm, mul_inv_cancel_right]
  let φc : P →* P :=
    { toFun := fun x ↦ x * (σ x)⁻¹, map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [map_mul, mul_inv_rev, hPcomm.is_comm.comm (σ y)⁻¹ (σ x)⁻¹, mul_assoc,
          ← mul_assoc y (σ x)⁻¹, hPcomm.is_comm.comm y (σ x)⁻¹]; group }
  have hφc_ker : φc.ker = N₃.subgroupOf P := by
    ext x; rw [MonoidHom.mem_ker]; dsimp [φc]
    rw [mul_inv_eq_one, Subgroup.mem_subgroupOf, ← hPC_eq, Subgroup.mem_inf, and_iff_right x.2]
    refine ⟨fun hσx ↦ ?_, fun hxC ↦ (Subtype.ext (by
      have hxN₃ : x.1 ∈ N₃ := hPC_eq ▸ ⟨x.2, hxC⟩
      change r * x.1 * r⁻¹ = x.1
      rw [Subgroup.mem_center_iff.mp (hNZ (hN₃N hxN₃)) r, mul_inv_cancel_right])).symm⟩
    have hcomm : Commute x.1 r := (mul_inv_eq_iff_eq_mul.mp (by
      simpa [σ, conjAutHom] using congrArg Subtype.val hσx.symm)).symm
    exact hnorm_eq ▸ Subgroup.centralizer_le_normalizer (R_syl : Set G)
      (Subgroup.mem_centralizer_iff.mpr fun u hu ↦ by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (show u ∈ Subgroup.zpowers r from hR_zp ▸ hu)
        exact (hcomm.zpow_right k).eq.symm)
  have hrng_card : Nat.card φc.range = 3 := by
    have hm := φc.ker.card_mul_index
    rw [Subgroup.index_ker, hφc_ker, card_subgroupOf hN₃_le_P, hN₃_card, hPcard,
      show 3 ^ b = 3 ^ (b - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hb1]] at hm
    exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 3) (b - 1)) hm
  have hσ_rng : ∀ w ∈ φc.range, σ w = w⁻¹ := by
    rintro _ ⟨x, rfl⟩; change σ (x * (σ x)⁻¹) = (x * (σ x)⁻¹)⁻¹
    rw [map_mul, map_inv, hσ_sq, mul_inv_rev, inv_inv, hPcomm.is_comm.comm (σ x) x⁻¹]
  have hdisj_P : N₃.subgroupOf P ⊓ φc.range = ⊥ := by
    by_contra hne
    have hgt : 1 < Nat.card (N₃.subgroupOf P ⊓ φc.range : Subgroup P) :=
      (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hgt.ne'
    let _ := Fintype.ofFinite (N₃.subgroupOf P ⊓ φc.range : Subgroup P)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g₀, hg₀⟩ := exists_prime_orderOf_dvd_card'
      (G := (N₃.subgroupOf P ⊓ φc.range : Subgroup P)) p hdvd
    have hp3 : p = 3 := (Nat.dvd_prime Nat.prime_three).mp
      (hrng_card ▸ hdvd.trans (Subgroup.card_dvd_of_le inf_le_right)) |>.resolve_left hp.ne_one
    subst hp3
    have hσ1 : σ g₀.1 = g₀.1 := (mul_inv_eq_one.mp (MonoidHom.mem_ker.mp
      (by rw [hφc_ker]; exact g₀.2.1))).symm
    have hsq : g₀ ^ 2 = 1 := by
      rw [sq]
      exact Subtype.ext (by
        rw [Subgroup.coe_mul, OneMemClass.coe_one,
          mul_eq_one_iff_eq_inv.mpr (hσ1.symm.trans (hσ_rng g₀.1 g₀.2.2))])
    have : 3 ∣ 2 := hg₀ ▸ orderOf_dvd_of_pow_eq_one hsq; omega
  obtain ⟨y₀, hy₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_of_prime_card hrng_card)
  let y : G := y₀.1.1; have hyP : y ∈ P := y₀.1.2
  have hy_ord : orderOf y = 3 :=
    (Subgroup.orderOf_coe y₀.1).trans ((Subgroup.orderOf_coe y₀).trans (hy₀.trans hrng_card))
  have hry : r * y * r⁻¹ = y⁻¹ := by
    simpa [σ, conjAutHom, y] using congrArg (Subtype.val : P → G) (hσ_rng y₀.1 y₀.2)
  let Y : Subgroup G := Subgroup.zpowers y
  have hr_normY : r ∈ Subgroup.normalizer (Y : Set G) := by
    have hcp : ∀ u : G, u * y * u⁻¹ = y⁻¹ → ∀ k : ℤ, u * y ^ k * u⁻¹ ∈ Y := fun u hu k ↦ ⟨-k, by
      calc y ^ (-k) = (u * y * u⁻¹) ^ k := by rw [zpow_neg, hu, inv_zpow]
        _ = u * y ^ k * u⁻¹ := by simp⟩
    have hr_inv : r⁻¹ * y * r = y⁻¹ := by
      have hc := (Subgroup.mem_center_iff.mp (hNZ hr_sq_N) y⁻¹).symm
      calc r⁻¹ * y * r = (r ^ 2)⁻¹ * (r * y * r⁻¹) * r ^ 2 := by rw [sq]; group
        _ = (r ^ 2)⁻¹ * y⁻¹ * r ^ 2 := by rw [hry]
        _ = y⁻¹ := by rw [mul_assoc, ← hc, inv_mul_cancel_left]
    exact Subgroup.mem_normalizer_iff.mpr fun z ↦
      ⟨fun hz ↦ let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz; hk ▸ hcp r hry k,
       fun hz ↦ let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz; by
         have h := hcp r⁻¹ (by simpa using hr_inv) k
         rw [inv_inv, hk, show r⁻¹ * (r * z * r⁻¹) * r = z by group] at h; exact h⟩
  let H : Subgroup G := Y ⊔ R
  have hHY_norm : (Y.subgroupOf H).Normal := by
    have hY_norm : Y ≤ Subgroup.normalizer (Y : Set G) := fun u hu ↦
      Subgroup.mem_normalizer_iff.mpr fun w ↦ ⟨fun hw ↦ Y.mul_mem (Y.mul_mem hu hw) (Y.inv_mem hu),
        fun hw ↦ by have h := Y.mul_mem (Y.mul_mem (Y.inv_mem hu) hw) hu; simpa [mul_assoc] using h⟩
    have hH_norm : H ≤ Subgroup.normalizer (Y : Set G) :=
      sup_le hY_norm (hR_zp ▸ Subgroup.zpowers_le.mpr hr_normY)
    exact ⟨fun ⟨u, _⟩ huY ⟨h, hhH⟩ ↦
      Subgroup.mem_subgroupOf.mpr ((Subgroup.mem_normalizer_iff.mp (hH_norm hhH) u).mp huY)⟩
  have hH_card : Nat.card H = 3 * 2 ^ a := by
    have hinf : Y.subgroupOf H ⊓ R.subgroupOf H = ⊥ :=
      disjoint_iff.mp <| Subgroup.disjoint_of_coprime_natCard <| by
        rw [card_subgroupOf le_sup_left, card_subgroupOf le_sup_right, Nat.card_zpowers, hy_ord,
          hRcard]; exact (by decide : Nat.Coprime 3 2).pow_right a
    have hsup : Y.subgroupOf H ⊔ R.subgroupOf H = ⊤ := by
      let S := Y.subgroupOf H ⊔ R.subgroupOf H
      have hH_le : H ≤ S.map H.subtype := sup_le
        (fun y hy ↦ ⟨⟨y, Subgroup.mem_sup_left hy⟩,
          Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mpr hy), rfl⟩)
        (fun r hr ↦ ⟨⟨r, Subgroup.mem_sup_right hr⟩,
          Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr hr), rfl⟩)
      exact eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ by
        obtain ⟨⟨y, hyH⟩, hyS, hyx⟩ := hH_le hx
        exact (show (⟨y, hyH⟩ : H) = ⟨x, hx⟩ from Subtype.ext hyx) ▸ hyS
    have hcs := Group.card_sup_mul_card_inf_of_normal (Y.subgroupOf H) (R.subgroupOf H)
    rw [hsup, hinf, Subgroup.card_top, Subgroup.card_bot, mul_one, card_subgroupOf le_sup_left,
      card_subgroupOf le_sup_right, Nat.card_zpowers, hy_ord, hRcard] at hcs; exact hcs
  have hYN₃ : Y ⊓ N₃ = ⊥ := eq_bot_iff.mpr fun x ⟨hxY, hxN₃⟩ ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxY
    have hinf : (⟨x, (Subgroup.zpowers_le.mpr hyP) hxY⟩ : P) ∈ N₃.subgroupOf P ⊓ φc.range :=
      ⟨hxN₃, (Subgroup.zpowers_le.mpr y₀.2) ⟨k, Subtype.ext (by simpa [y] using hk)⟩⟩
    rw [hdisj_P, Subgroup.mem_bot] at hinf; exact congrArg Subtype.val hinf
  have hN₃H_inf : N₃ ⊓ H = ⊥ := eq_bot_iff.mpr fun g ⟨hgN₃, hgH⟩ ↦ by
    have hquot_card : Nat.card (H ⧸ Y.subgroupOf H) = 2 ^ a := by
      have hm := (Y.subgroupOf H).card_mul_index
      rw [Subgroup.index_eq_card, card_subgroupOf le_sup_left, Nat.card_zpowers, hy_ord,
        hH_card] at hm; exact Nat.mul_left_cancel (by decide : 0 < 3) hm
    have hqpow : (QuotientGroup.mk (⟨g, hgH⟩ : H) : H ⧸ Y.subgroupOf H) ^ (2 ^ a) = 1 :=
      hquot_card ▸ pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqpow
    have hg2a : g ^ (2 ^ a) = 1 :=
      Subgroup.mem_bot.mp (hYN₃ ▸ Subgroup.mem_inf.mpr ⟨hqpow, N₃.pow_mem hgN₃ _⟩)
    have hg3b : g ^ (3 ^ (b - 1)) = 1 :=
      congrArg Subtype.val (hN₃_card ▸ pow_card_eq_one' (x := (⟨g, hgN₃⟩ : N₃)))
    exact orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <| ((by decide : Nat.Coprime 2 3).pow a
      (b - 1)).gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hg2a)
        (orderOf_dvd_of_pow_eq_one hg3b)
  have hN₃_Z : N₃ ≤ Subgroup.center G := hN₃N.trans hNZ
  have hN₃_norm : N₃.Normal := Subgroup.normal_of_le_center hN₃_Z
  have hcompl_NH := Subgroup.isComplement'_of_card_mul_and_disjoint (by
    rw [hN₃_card, hH_card, hcard, show 3 ^ b = 3 ^ (b - 1) * 3 by
      rw [← pow_succ, Nat.sub_add_cancel hb1]]; ring) (disjoint_iff.mpr hN₃H_inf)
  have hH_norm : H.Normal := ⟨fun h hh g ↦ by
    obtain ⟨⟨n, h'⟩, hnh'⟩ := hcompl_NH.surjective g
    have hcomm := (Subgroup.mem_center_iff.mp (hN₃_Z n.2) (h'.1 * h * h'.1⁻¹)).symm
    have heq : g * h * g⁻¹ = h'.1 * h * h'.1⁻¹ := by
      calc g * h * g⁻¹ = (n.1 * h'.1) * h * (n.1 * h'.1)⁻¹ := by rw [← hnh']
        _ = n.1 * (h'.1 * h * h'.1⁻¹) * n.1⁻¹ := by group
        _ = h'.1 * h * h'.1⁻¹ := by rw [hcomm, mul_inv_cancel_right]
    exact heq ▸ H.mul_mem (H.mul_mem h'.2 hh) (H.inv_mem h'.2)⟩
  let eGH : G ≃* N₃ × H := (Subgroup.mulEquivProdOfNormalIsComplement hcompl_NH).symm
  let eN₃' : N₃ ≃* Multiplicative (ZMod (3 ^ (b - 1))) :=
    hN₃_card ▸ (zmodCyclicMulEquiv hN₃_cyc).symm
  let yH : H := ⟨y, (le_sup_left : Y ≤ H) (Subgroup.mem_zpowers y)⟩
  let rH : H := ⟨r, (le_sup_right : R ≤ H) hrR⟩
  have hyH_ord : orderOf yH = 3 := (Subgroup.orderOf_coe yH).symm.trans hy_ord
  have hrH_ord : orderOf rH = 2 ^ a := (Subgroup.orderOf_coe rH).symm.trans hr_ord
  have hrHyH : rH * yH * rH⁻¹ = yH ^ (ZMod.cast ((invUnit 3 : (ZMod 3)ˣ) : ZMod 3) : ℤ) := by
    rw [show (ZMod.cast ((invUnit 3 : (ZMod 3)ˣ) : ZMod 3) : ℤ) = 2 by rw [invUnit_def]; decide]
    calc rH * yH * rH⁻¹ = yH⁻¹ := Subtype.ext hry
      _ = yH ^ 3 * yH⁻¹ := by rw [← hyH_ord, pow_orderOf_eq_one, one_mul]
      _ = yH ^ (2 : ℤ) := by group
  have hdisj_yHrH : Subgroup.zpowers yH ⊓ Subgroup.zpowers rH = ⊥ :=
    disjoint_iff.mp <| Subgroup.disjoint_of_coprime_natCard <| by
      rw [Nat.card_zpowers, Nat.card_zpowers, hyH_ord, hrH_ord]
      exact (by decide : Nat.Coprime 3 2).pow_right a
  exact ⟨eGH.trans (eN₃'.prodCongr (SplitMetacyclicGroup.mulEquivOfOrder (by decide : 3 ≠ 0)
    (pow_ne_zero a (by decide)) (invUnit_pow_two_pow 3 ha) hyH_ord hrH_ord hrHyH hdisj_yHrH
    hH_card).symm)⟩

/-- **Lemma 5** (`\label{Liii}`, `Largesum.tex:491-520`): if $G$ is a finite $\{2, 3\}$-group with
minimum cyclic-subgroup index $3$ and no cyclic Sylow subgroup in $Z(G)$, then $|G| = 2^a 3^b$
($a \ge 1$, $b \ge 2$), $G \simeq^* C_{3^{b-1}} \times (C_3 \rtimes C_{2^a})$, and
$\psi'(G) = \frac{1}{3} + \left(\frac{5}{3} + \frac{1}{\psi(2^a)}\right) \frac{1}{\psi(3^b)}$. -/
theorem lemma5_index_three_two_three {G : Type*} [Group G] [Finite G]
    (hmin : minCyclicIndex G = 3) (hpf : (Nat.card G).primeFactors = {2, 3})
    (hZ : NoCyclicSylowInCenter G) :
    ∃ (a b : ℕ) (ha : 1 ≤ a) (_hb : 2 ≤ b), Nat.card G = 2 ^ a * 3 ^ b ∧
      Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
        SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha)) ∧
      Group.normalizedElementOrderSum G =
        1 / 3 + (5 / 3 + 1 / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)) *
          (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
  classical
  have hpos := Nat.card_pos (α := G)
  have hcard : Nat.card G = 2 ^ (Nat.card G).factorization 2 *
      3 ^ (Nat.card G).factorization 3 := by
    have hp := Nat.prod_primeFactors_pow_factorization hpos.ne'
    rwa [hpf, Finset.prod_pair (by decide)] at hp
  have ha : 1 ≤ (Nat.card G).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors (by simp [hpf]))
  have hb1 : 1 ≤ (Nat.card G).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors (by simp [hpf]))
  set a := (Nat.card G).factorization 2; set b := (Nat.card G).factorization 3
  have h2a_s : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ha]
  have h3b_s : 3 ^ b = 3 ^ (b - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hb1]
  obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G; rw [hmin] at hCidx
  have hCcard : Nat.card C = 2 ^ a * 3 ^ (b - 1) :=
    card_of_idx (by decide) hCidx (by rw [hcard, h3b_s, ← mul_assoc])
  obtain ⟨R₀, hR₀⟩ := exists_subgroup_card_eq_of_isCyclic (C := C) ⟨3 ^ (b - 1), hCcard⟩
  let R : Subgroup G := R₀.map C.subtype; have hRC : R ≤ C := Subgroup.map_subtype_le R₀
  have hRcard : Nat.card R = 2 ^ a := (card_map_hom C.subtype C.subtype_injective _).trans hR₀
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨R_syl, hR_eq⟩ : ∃ R_syl : Sylow 2 G, (R_syl : Subgroup G) = R :=
    ⟨Sylow.ofCard R (by
      rw [hRcard, ← sylow_card_of_mul Nat.prime_three (by decide) hcard (default : Sylow 2 G),
        Sylow.card_eq_multiplicity]), Sylow.coe_ofCard _ _⟩
  obtain ⟨hnorm_eq, eS, hker_le_C, hker_le_Z, hsurj, hker_card⟩ :=
    sylow2_action_props ha hb1 hcard hZ hCidx R_syl (hR_eq ▸ hRC)
  let φ := (eS.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 2 G))
  let N := φ.ker; have hNcyc : IsCyclic N := Subgroup.isCyclic_of_le hker_le_C
  let A : Subgroup G := (alternatingGroup (Fin 3)).comap φ
  have hANorm : A.Normal := Subgroup.Normal.comap alternatingGroup.normal φ
  have hperm6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have halt3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have hAidx : A.index = 2 := by
    rw [Subgroup.index_comap_of_surjective _ hsurj, Subgroup.index_eq_card]
    have hmul := (alternatingGroup (Fin 3)).card_mul_index
    rw [halt3, hperm6, Subgroup.index_eq_card] at hmul; omega
  have hAcard : Nat.card A = 2 ^ (a - 1) * 3 ^ b :=
    card_of_idx (by decide) hAidx (by rw [hcard, h2a_s, mul_right_comm])
  have hNA : N ≤ A := fun x hx ↦ by
    change φ x ∈ alternatingGroup (Fin 3); rw [MonoidHom.mem_ker.mp hx]; exact Subgroup.one_mem _
  have hAcomm : IsMulCommutative A := by
    let ψA : A →* alternatingGroup (Fin 3) := (φ.comp A.subtype).codRestrict _ fun x ↦ x.2
    have : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card halt3
    exact MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center ψA fun x hx ↦
      Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext ((Subgroup.mem_center_iff.mp (hker_le_Z
        (MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))))) y.1)
  have hA_nc : ¬ IsCyclic A := fun _ ↦ by
    have hle := minCyclicIndex_le_index (C := A); rw [hmin, hAidx] at hle; omega
  let P₀ : Sylow 3 A := default; let P : Subgroup G := (P₀ : Subgroup A).map A.subtype
  have hPA : P ≤ A := Subgroup.map_subtype_le (P₀ : Subgroup A)
  have hPcard : Nat.card P = 3 ^ b := (card_map_hom A.subtype A.subtype_injective _).trans
    (sylow_card_of_mul Nat.prime_two (by decide) (hAcard.trans (mul_comm _ _)) P₀)
  let _ : Unique (Sylow 3 A) := Sylow.unique_of_normal P₀
    ⟨fun x hx u ↦ by simpa [hAcomm.is_comm.comm u x] using hx⟩
  have hPnorm : P.Normal := ⟨fun p hp g ↦ by
    have hleA : P.map (MulAut.conj g).toMonoidHom ≤ A :=
      fun _ ⟨x, hx, h⟩ ↦ h ▸ hANorm.conj_mem x (hPA hx) g
    let Q₀ : Sylow 3 A := Sylow.ofCard ((P.map (MulAut.conj g).toMonoidHom).subgroupOf A) (by
      rw [card_subgroupOf hleA, card_map_hom _ (MulAut.conj g).injective _, hPcard,
        ← sylow_card_of_mul Nat.prime_two (by decide) (hAcard.trans (mul_comm _ _)) P₀,
        Sylow.card_eq_multiplicity])
    have hmap :=
      congrArg (Subgroup.map A.subtype) (congrArg Sylow.toSubgroup (Subsingleton.elim Q₀ P₀))
    dsimp only [Q₀] at hmap; rw [Sylow.coe_ofCard, Subgroup.map_subgroupOf_eq_of_le hleA] at hmap
    have hm : g * p * g⁻¹ ∈ P.map (MulAut.conj g).toMonoidHom := ⟨p, hp, rfl⟩; rwa [hmap] at hm⟩
  have hPcomm : IsMulCommutative P := ⟨⟨fun x y ↦ Subtype.ext
    (by simpa using congrArg Subtype.val (hAcomm.is_comm.comm ⟨x.1, hPA x.2⟩ ⟨y.1, hPA y.2⟩))⟩⟩
  obtain ⟨RA₀, hRA₀⟩ := exists_subgroup_card_eq_of_isCyclic (C := N) ⟨3 ^ (b - 1), hker_card⟩
  let RA : Subgroup G := RA₀.map N.subtype; have hRAN : RA ≤ N := Subgroup.map_subtype_le RA₀
  have hRA_card : Nat.card RA = 2 ^ (a - 1) :=
    (card_map_hom N.subtype N.subtype_injective _).trans hRA₀
  have : (RA.subgroupOf A).Normal := ⟨fun x hx u ↦ by simpa [hAcomm.is_comm.comm u x] using hx⟩
  have : (P.subgroupOf A).Normal := ⟨fun x hx u ↦ by simpa [hAcomm.is_comm.comm u x] using hx⟩
  have hcop_AP : (Nat.card (RA.subgroupOf A)).Coprime (Nat.card (P.subgroupOf A)) := by
    rw [card_subgroupOf (hRAN.trans hNA), card_subgroupOf hPA, hRA_card, hPcard]
    exact (by decide : Nat.Coprime 2 3).pow _ _
  have eA : A ≃* RA.subgroupOf A × P.subgroupOf A := (Subgroup.mulEquivProdOfNormalIsComplement
    (Subgroup.isComplement'_of_coprime (by
      rw [card_subgroupOf (hRAN.trans hNA), card_subgroupOf hPA, hRA_card, hPcard, hAcard])
      hcop_AP)).symm
  have hRA_cyc : IsCyclic RA := Subgroup.isCyclic_of_le hRAN
  have hP_nc : ¬ IsCyclic P := fun hPcyc ↦ by
    have : IsCyclic (RA.subgroupOf A × P.subgroupOf A) := Group.isCyclic_prod_iff.mpr
      ⟨isCyclic_subgroupOf hRA_cyc (hRAN.trans hNA), isCyclic_subgroupOf hPcyc hPA, hcop_AP⟩
    exact hA_nc (isCyclic_of_surjective eA.symm.toMonoidHom eA.symm.surjective)
  have hb2 : 2 ≤ b := IsPGroup.two_le_of_card_prime_pow_not_isCyclic Nat.prime_three hPcard hP_nc
  obtain ⟨N₃₀, hN₃₀⟩ := exists_subgroup_card_eq_of_isCyclic (C := N)
    ⟨2 ^ (a - 1), by rw [hker_card, mul_comm]⟩
  let N₃ : Subgroup G := N₃₀.map N.subtype; have hN₃N : N₃ ≤ N := Subgroup.map_subtype_le N₃₀
  have hN₃_card : Nat.card N₃ = 3 ^ (b - 1) :=
    (card_map_hom N.subtype N.subtype_injective _).trans hN₃₀
  have hN₃_le_P : N₃ ≤ P := fun x hx ↦ by
    obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (n := b - 1)
      ((card_subgroupOf (hN₃N.trans hNA)).trans hN₃_card)).exists_le_sylow
    rw [Subsingleton.elim Q P₀] at hQ; exact ⟨⟨x, hNA (hN₃N hx)⟩, hQ hx, rfl⟩
  have hN₃_idxP : (N₃.subgroupOf P).index = 3 :=
    sub_idx_of_card hN₃_le_P (pow_pos (by decide) _) hN₃_card (by rw [hPcard, h3b_s])
  have hPC_eq : P ⊓ C = N₃ := (Subgroup.eq_of_le_of_card_ge
    (le_inf hN₃_le_P (hN₃N.trans hker_le_C)) (by
      have hd1 : Nat.card (P ⊓ C : Subgroup G) ∣ 3 ^ b :=
        hPcard ▸ Subgroup.card_dvd_of_le inf_le_left
      have hd2 : Nat.card (P ⊓ C : Subgroup G) ∣ 2 ^ a * 3 ^ (b - 1) :=
        hCcard ▸ Subgroup.card_dvd_of_le inf_le_right
      exact hN₃_card ▸ Nat.le_of_dvd (pow_pos (by decide) _)
        ((((by decide : Nat.Coprime 3 2).pow b a).coprime_dvd_left hd1).dvd_of_dvd_mul_left
          hd2))).symm
  have hstruct := lemma5_semidirect_split ha hb1 hcard hZ R_syl (hR_eq ▸ hRC) hnorm_eq
    (hR_eq ▸ hRcard) φ hker_le_Z hker_le_C hPnorm hPcard hPcomm hN₃N hN₃_le_P hN₃_card hPC_eq
  have hsum := lemma5_sum_rel hnorm_eq eS
  have hAsum : Monoid.elementOrderSum A =
      Nat.cyclicElementOrderSum (2 ^ (a - 1)) * Monoid.elementOrderSum P := by
    let _ := isCyclic_subgroupOf hRA_cyc (hRAN.trans hNA)
    rw [Monoid.elementOrderSum_congr eA, Monoid.elementOrderSum_prod_of_coprime hcop_AP,
      IsCyclic.elementOrderSum_eq (RA.subgroupOf A), card_subgroupOf (hRAN.trans hNA), hRA_card,
      Monoid.elementOrderSum_congr (Subgroup.subgroupOfEquivOfLe hPA)]
  have hPpsi := (lemma4_noncyclic_three_group hPcard hP_nc ⟨N₃.subgroupOf P,
    isCyclic_subgroupOf (Subgroup.isCyclic_of_le (hN₃N.trans hker_le_C)) hN₃_le_P, hN₃_idxP⟩).1
  set A2 := (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)
  set A1 := (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ)
  set B3 := (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)
  set B1 := (Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ)
  have hposA : A2 ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) a))).ne'
  have hposB : B3 ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) b))).ne'
  have hA_rat := lemma1_pred Nat.prime_two ha; norm_num at hA_rat
  have hB_rat := lemma1_pred Nat.prime_three hb1; norm_num at hB_rat
  have hP_rat : (Monoid.elementOrderSum P : ℚ) / B3 = 1 / 3 + (14 / 3) * (1 / B3) := by
    simpa [Group.normalizedElementOrderSum_def, hPcard] using hPpsi
  have hN_sum : Monoid.elementOrderSum N =
      Nat.cyclicElementOrderSum (2 ^ (a - 1)) * Nat.cyclicElementOrderSum (3 ^ (b - 1)) := by
    rw [IsCyclic.elementOrderSum_eq N, hker_card,
      ((by decide : Nat.Coprime 2 3).pow _ _).cyclicElementOrderSum_mul]
  have hC_sum : Monoid.elementOrderSum C =
      Nat.cyclicElementOrderSum (2 ^ a) * Nat.cyclicElementOrderSum (3 ^ (b - 1)) := by
    rw [IsCyclic.elementOrderSum_eq C, hCcard,
      ((by decide : Nat.Coprime 2 3).pow _ _).cyclicElementOrderSum_mul]
  have hsumQ : (Monoid.elementOrderSum G : ℚ) =
      A1 * (Monoid.elementOrderSum P : ℚ) + 3 * (A2 * B1) - 3 * (A1 * B1) := by
    have hQ : (Monoid.elementOrderSum G : ℚ) + 3 * (Monoid.elementOrderSum N : ℚ) =
        (Monoid.elementOrderSum A : ℚ) + 3 * (Monoid.elementOrderSum C : ℚ) := by
      exact_mod_cast hsum
    rw [hAsum, hC_sum, hN_sum] at hQ; push_cast at hQ; linarith
  have hGcyc : (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) = A2 * B3 := by
    rw [hcard, ((by decide : Nat.Coprime 2 3).pow a b).cyclicElementOrderSum_mul]; push_cast; rfl
  refine ⟨a, b, ha, hb2, hcard, hstruct, ?_⟩
  calc Group.normalizedElementOrderSum G
      = (A1 / A2) * ((Monoid.elementOrderSum P : ℚ) / B3) + 3 * (B1 / B3) -
          3 * (A1 / A2) * (B1 / B3) := by
        rw [Group.normalizedElementOrderSum_def, hGcyc, hsumQ]; field_simp [hposA, hposB]
    _ = _ := by rw [hA_rat, hP_rat, hB_rat]; ring

end Lemma5

section Lemma6

private lemma Nat.multiplicity_pow_two_sub_one_ge {m : ℕ} (hm : 4 ≤ m) : 16 * 2 ^ (m - 1) ≤
    2 ^ (2 * m - 1) := by
  have h1 : 16 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  rw [show 2 ^ (2 * m - 1) = 2 ^ m * 2 ^ (m - 1) by rw [← pow_add]; congr 1; omega]
  exact Nat.mul_le_mul_right _ h1

private lemma not_isMulCommutative_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hB : ¬ IsMulCommutative B) : ¬ IsMulCommutative A := fun hc ↦
  hB ⟨⟨fun x y ↦ by simpa using congrArg e (hc.is_comm.comm (e.symm x) (e.symm y))⟩⟩

private lemma three_mul_elementOrderSum_le_of_cyclic_index_two {M : Type*} [Group M]
    {m : ℕ} (hm : 3 ≤ m) (hcard : Nat.card M = 2 ^ m) (hnc : ¬ IsCyclic M)
    {A : Subgroup M} [IsCyclic A] (hA : A.index = 2) :
    (4 ≤ m → 3 * Monoid.elementOrderSum M ≤ 2 ^ (2 * m) + 5) ∧
      (m = 3 → 3 * Monoid.elementOrderSum M ≤ 81 ∧
        (IsMulCommutative M → 3 * Monoid.elementOrderSum M ≤ 69)) := by
  have h2m : ∀ k, 4 ≤ k → 2 ^ (2 * k) = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1) :=
    fun k hk ↦ by rw [← two_mul, ← pow_succ']; congr 1; omega
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hA with
    h | ⟨hm4, ⟨e⟩⟩ | ⟨hm3, ⟨e⟩⟩ | ⟨hm3, ⟨e⟩⟩ | ⟨hm4, ⟨e⟩⟩
  · obtain ⟨e⟩ := h
    have hs := Monoid.three_mul_elementOrderSum_zmod_two_prod_two_pow (n := m) (by omega)
    rw [← Monoid.elementOrderSum_congr e] at hs
    exact ⟨fun _ ↦ hs.le, fun h3 ↦ ⟨by rw [hs, h3]; norm_num, fun _ ↦ by rw [hs, h3]; norm_num⟩⟩
  · have hs := ModularMaximalCyclicGroup.three_mul_elementOrderSum_two_sub_three hm4
    rw [← Monoid.elementOrderSum_congr e] at hs; exact ⟨fun _ ↦ hs.le, fun _ ↦ by omega⟩
  · have hs := DihedralGroup.three_mul_elementOrderSum_two_pow (n := m) (by omega)
    rw [← Monoid.elementOrderSum_congr e] at hs
    refine ⟨fun hm4 ↦ ?_, fun h3 ↦ ⟨by rw [hs, h3]; norm_num, fun hc ↦ False.elim ?_⟩⟩
    · have := h2m m hm4; have := Nat.multiplicity_pow_two_sub_one_ge hm4
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    · exact not_isMulCommutative_of_mulEquiv e
        (isMaximalClassPGroup_two_dihedralGroup_two_pow (by omega : 2 ≤ m - 1)).not_isMulCommutative
        hc
  · have hs := QuaternionGroup.three_mul_elementOrderSum_two_pow (n := m) (by omega)
    rw [← Monoid.elementOrderSum_congr e] at hs
    refine ⟨fun hm4 ↦ ?_, fun h3 ↦ ⟨by rw [hs, h3]; norm_num, fun hc ↦ False.elim ?_⟩⟩
    · have := h2m m hm4; have := Nat.multiplicity_pow_two_sub_one_ge hm4
      have : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
      omega
    · exact not_isMulCommutative_of_mulEquiv e
        (QuaternionGroup.isMaximalClassPGroup_two_pow (by omega : 1 ≤ m - 2)).not_isMulCommutative
        hc
  · have hs := SemidihedralGroup.three_mul_elementOrderSum_sub_four hm4
    rw [← Monoid.elementOrderSum_congr e] at hs
    refine ⟨fun hm4' ↦ ?_, fun _ ↦ by omega⟩
    have := h2m m hm4'; have := Nat.multiplicity_pow_two_sub_one_ge hm4'; omega

private lemma lemma6_order_eight {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 2 ^ 3) (hord : ∀ g : G, orderOf g ∣ 2 ^ (3 - 2)) :
    Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      Group.normalizedElementOrderSum G = 15 / 43 := by
  let _ := Fintype.ofFinite G
  let V8 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have hsq : ∀ g : G, g ^ 2 = 1 := fun g ↦ orderOf_dvd_iff_pow_eq_one.mp (hord g)
  have hcomm : IsMulCommutative G := ⟨⟨fun a b ↦ by
    have hi : ∀ x : G, x⁻¹ = x := fun x ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq x)
    calc a * b = (a * b)⁻¹ := (hi (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hi b, hi a]⟩⟩
  obtain ⟨e1⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow Nat.prime_two
    (Monoid.exponent_dvd_of_forall_pow_eq_one hsq) hcard
  let e2 : Multiplicative (Fin 3 → ZMod 2) ≃* V8 :=
    ⟨⟨fun f ↦ (.ofAdd (f.toAdd 0), .ofAdd (f.toAdd 1), .ofAdd (f.toAdd 2)),
      fun p ↦ .ofAdd ![p.1.toAdd, p.2.1.toAdd, p.2.2.toAdd],
      fun f ↦ Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> rfl),
      fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let e := e1.trans e2
  have hsum15 : Monoid.elementOrderSum V8 = 15 := by
    have hsq3 : ∀ x : V8, x ^ 2 = 1 := fun ⟨a, b, c⟩ ↦ by
      have h2 : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := fun z ↦
        Multiplicative.toAdd.injective
          (by rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self 2, zero_mul])
      exact Prod.ext (h2 a) (Prod.ext (h2 b) (h2 c))
    rw [Monoid.elementOrderSum_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1),
      orderOf_one]
    have her : ∀ x ∈ Finset.univ.erase (1 : V8), orderOf x = 2 := fun x hx ↦
      orderOf_eq_prime (hsq3 x) (Finset.mem_erase.mp hx).1
    rw [Finset.sum_congr rfl her, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
      show Fintype.card V8 = 8 by simp [V8, Fintype.card_prod]]; norm_num
  have h43 : Nat.cyclicElementOrderSum (2 ^ 3) = 43 := by
    have h3 := Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow 3; omega
  refine ⟨⟨e⟩, ?_⟩
  rw [Group.normalizedElementOrderSum_congr e, Group.normalizedElementOrderSum_def, hsum15,
    Nat.card_eq_fintype_card, show Fintype.card V8 = 2 ^ 3 by simp [V8, Fintype.card_prod], h43]
  norm_num

private lemma lemma6_order_ge_sixteen {G : Type*} [Group G] [Finite G] {n : ℕ}
    (h2 : IsPGroup 2 G) (hno2 : ∀ C : Subgroup G, IsCyclic C → C.index ≠ 2)
    (hcard : Nat.card G = 2 ^ n) (hnc : ¬ IsCyclic G) (hn4 : 4 ≤ n)
    (hord_dvd : ∀ g : G, orderOf g ∣ 2 ^ (n - 2)) :
    Group.normalizedElementOrderSum G < 1 / 3 := by
  classical
  let _ := Fintype.ofFinite G
  have h2n_s : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hrk : ¬ (2 ^ Group.rank G ≤ 2) := by
    rw [← IsPGroup.natCard_quotient_frattini_eq_pow_rank h2,
      ← IsPGroup.isCyclic_iff_natCard_quotient_frattini_le h2]; exact hnc
  have hrank : 2 ≤ Group.rank G := by
    by_contra hlt; rcases (by omega : Group.rank G = 0 ∨ Group.rank G = 1) with hr | hr <;>
      exact hrk (by simp [hr])
  obtain ⟨eF⟩ := IsPGroup.nonempty_quotient_frattini_mulEquiv h2
  let V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let proj : Multiplicative (Fin (Group.rank G) → ZMod 2) →* V4 :=
    { toFun := fun f ↦ (.ofAdd (f.toAdd ⟨0, by omega⟩), .ofAdd (f.toAdd ⟨1, by omega⟩))
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hproj_surj : Function.Surjective proj := fun ⟨x, y⟩ ↦
    ⟨.ofAdd fun i ↦ if i.1 = 0 then x.toAdd else y.toAdd, Prod.ext rfl rfl⟩
  let π : G →* V4 := proj.comp (eF.toMonoidHom.comp (QuotientGroup.mk' (frattini G)))
  have hπ_surj : Function.Surjective π :=
    hproj_surj.comp (eF.surjective.comp (QuotientGroup.mk'_surjective _))
  let N := π.ker
  have hNidx : N.index = 4 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hπ_surj, Subgroup.card_top, Nat.card_prod]
    simp_rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hNcard : Nat.card N = 2 ^ (n - 2) := card_of_idx (by decide) hNidx
    (by rw [hcard, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.sub_add_cancel (by omega)])
  suffices hlt : 3 * Monoid.elementOrderSum G < Nat.cyclicElementOrderSum (2 ^ n) by
    rw [Group.normalizedElementOrderSum_def, hcard, div_lt_div_iff₀
      (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) n)))
      (by norm_num : (0 : ℚ) < 3)]
    simpa [mul_comm, one_mul] using (by exact_mod_cast hlt :
      (3 * Monoid.elementOrderSum G : ℚ) < (Nat.cyclicElementOrderSum (2 ^ n) : ℚ))
  by_cases hNcyc : IsCyclic N
  · let K₁ := (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).ker
    let K₂ := (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).ker
    let d3 : V4 →* Multiplicative (ZMod 2) :=
      { toFun := fun p ↦ p.1 * p.2, map_one' := mul_one 1
        map_mul' := fun p q ↦ mul_mul_mul_comm p.1 q.1 p.2 q.2 }
    let K₃ := d3.ker
    have hKidx : ∀ f : V4 →* Multiplicative (ZMod 2), Function.Surjective f → f.ker.index = 2 :=
      fun f hf ↦ by
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hK₁idx := hKidx (MonoidHom.fst _ _) Prod.fst_surjective
    have hK₂idx := hKidx (MonoidHom.snd _ _) Prod.snd_surjective
    have hK₃idx := hKidx d3 (fun z ↦ ⟨(z, 1), mul_one z⟩)
    let M₁ := K₁.comap π; let M₂ := K₂.comap π; let M₃ := K₃.comap π
    have hV4_tri : ∀ p : V4, (p = 1 ∧ p ∈ K₁ ∧ p ∈ K₂ ∧ p ∈ K₃) ∨
        (p ∈ K₁ ∧ p ∉ K₂ ∧ p ∉ K₃) ∨ (p ∉ K₁ ∧ p ∈ K₂ ∧ p ∉ K₃) ∨
        (p ∉ K₁ ∧ p ∉ K₂ ∧ p ∈ K₃) := by
      have hz2 : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = .ofAdd 1 := fun z ↦ by
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) z.toAdd with h | h <;>
          [left; right] <;> exact Multiplicative.toAdd.injective h
      rintro ⟨x, y⟩; rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;>
        simp only [K₁, K₂, K₃, d3, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk] <;>
          decide
    have hcov : Monoid.elementOrderSum G + 2 * Monoid.elementOrderSum N =
        Monoid.elementOrderSum M₁ + Monoid.elementOrderSum M₂ + Monoid.elementOrderSum M₃ := by
      rw [Monoid.elementOrderSum_eq_sum, elementOrderSum_ite N, elementOrderSum_ite M₁,
        elementOrderSum_ite M₂, elementOrderSum_ite M₃, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rcases hV4_tri (π g) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hgN : g ∈ N := MonoidHom.mem_ker.mpr h1
        simp only [hgN, ↓reduceIte, show g ∈ M₁ from h2, show g ∈ M₂ from h3,
          show g ∈ M₃ from h4]; ring
      · have hgN : g ∉ N := fun h ↦ h2 ((MonoidHom.mem_ker.mp h).symm ▸ K₂.one_mem)
        simp [hgN, show g ∈ M₁ from h1, show g ∉ M₂ from h2, show g ∉ M₃ from h3]
      · have hgN : g ∉ N := fun h ↦ h1 ((MonoidHom.mem_ker.mp h).symm ▸ K₁.one_mem)
        simp [hgN, show g ∉ M₁ from h1, show g ∈ M₂ from h2, show g ∉ M₃ from h3]
      · have hgN : g ∉ N := fun h ↦ h1 ((MonoidHom.mem_ker.mp h).symm ▸ K₁.one_mem)
        simp [hgN, show g ∉ M₁ from h1, show g ∉ M₂ from h2, show g ∈ M₃ from h3]
    have hM_bound : ∀ K : Subgroup V4, K.index = 2 →
        (4 ≤ n - 1 → 3 * Monoid.elementOrderSum (K.comap π) ≤ 2 ^ (2 * (n - 1)) + 5) ∧
          (n - 1 = 3 → 3 * Monoid.elementOrderSum (K.comap π) ≤ 81 ∧
            (IsMulCommutative (K.comap π) → 3 * Monoid.elementOrderSum (K.comap π) ≤ 69)) :=
      fun K hKidx ↦ by
        let M := K.comap π
        have hNM : N ≤ M := fun x hx ↦ by
          change π x ∈ K; rw [MonoidHom.mem_ker.mp hx]; exact K.one_mem
        have hMidx : M.index = 2 := Subgroup.index_comap_of_surjective _ hπ_surj ▸ hKidx
        have hMcard : Nat.card M = 2 ^ (n - 1) :=
          card_of_idx (by decide) hMidx (by rw [hcard, h2n_s])
        have hNM_idx : (N.subgroupOf M).index = 2 := sub_idx_of_card hNM (pow_pos (by decide) _)
          hNcard (by rw [hMcard, ← pow_succ, show n - 2 + 1 = n - 1 by omega])
        have : IsCyclic (N.subgroupOf M) := isCyclic_subgroupOf hNcyc hNM
        exact three_mul_elementOrderSum_le_of_cyclic_index_two (by omega) hMcard
          (fun _ ↦ hno2 M inferInstance hMidx) hNM_idx
    have hN3 : 3 * Monoid.elementOrderSum N = 2 ^ (2 * n - 3) + 1 := by
      rw [IsCyclic.elementOrderSum_eq N, hNcard,
        Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow (n - 2)]; congr 2; omega
    have hcov3 : 3 * Monoid.elementOrderSum G + 2 * (3 * Monoid.elementOrderSum N) =
        3 * Monoid.elementOrderSum M₁ + 3 * Monoid.elementOrderSum M₂ +
          3 * Monoid.elementOrderSum M₃ := by linarith [hcov]
    rcases eq_or_lt_of_le hn4 with rfl | hn5
    · let conjN := conjAutHom N π.normal_ker
      have hN_ker : N ≤ conjN.ker := fun x hx ↦ MonoidHom.mem_ker.mpr <| MulEquiv.ext fun y ↦
        Subtype.ext (by
          have hc : x * y.1 = y.1 * x := congrArg Subtype.val (hNcyc.commGroup.mul_comm ⟨x, hx⟩ y)
          change x * y.1 * x⁻¹ = y.1; rw [hc]; group)
      have haut2 : Nat.card (MulAut N) = 2 := by rw [IsCyclic.card_mulAut, hNcard]; decide
      have hdvd2 : conjN.ker.index ∣ 2 := by
        rw [← haut2, Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card conjN.range
      obtain ⟨M₀, hNM₀, hM₀idx, hM₀_cent⟩ :
          ∃ M₀ : Subgroup G, N ≤ M₀ ∧ M₀.index = 2 ∧ N.subgroupOf M₀ ≤ Subgroup.center M₀ := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
        · refine ⟨M₁, fun x hx ↦ by change (π x).1 = 1; rw [MonoidHom.mem_ker.mp hx]; rfl,
            by rw [Subgroup.index_comap_of_surjective _ hπ_surj, hK₁idx], fun x hx ↦
              Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext <| by
                have hc := congrArg (Subtype.val : N → G) (DFunLike.congr_fun
                  (MonoidHom.mem_ker.mp (show y.1 ∈ conjN.ker from
                    (Subgroup.index_eq_one.mp h1).symm ▸ Subgroup.mem_top y.1)) ⟨x.1, hx⟩)
                change y.1 * x.1 * y.1⁻¹ = x.1 at hc
                simpa [Subgroup.coe_mul] using mul_inv_eq_iff_eq_mul.mp hc⟩
        · exact ⟨conjN.ker, hN_ker, h2, fun x hx ↦ Subgroup.mem_center_iff.mpr fun y ↦
            Subtype.ext <| by
              have hc := congrArg (Subtype.val : N → G)
                (DFunLike.congr_fun (MonoidHom.mem_ker.mp y.2) ⟨x.1, hx⟩)
              change y.1 * x.1 * y.1⁻¹ = x.1 at hc
              simpa [Subgroup.coe_mul] using mul_inv_eq_iff_eq_mul.mp hc⟩
      have hNM₀_idx : (N.subgroupOf M₀).index = 2 := by
        have hrel := Subgroup.relIndex_mul_index hNM₀
        rw [Subgroup.relIndex, hM₀idx, hNidx] at hrel; omega
      have : (N.subgroupOf M₀).Normal := Subgroup.normal_of_index_eq_two hNM₀_idx
      have hM₀comm : IsMulCommutative M₀ :=
        isMulComm_of_ker_center_idx_prime hM₀_cent Nat.prime_two hNM₀_idx
      have hM₀card : Nat.card M₀ = 8 := card_of_idx (by decide) hM₀idx (by rw [hcard]; decide)
      have hne_N : M₀ ≠ N := fun h ↦ by rw [h, hNidx] at hM₀idx; omega
      obtain ⟨x, hxM₀, hxN⟩ := IsConcreteLE.not_le_iff_exists.mp
        (fun hle ↦ hne_N (le_antisymm hle hNM₀))
      have hmem_eq : ∀ K : Subgroup V4, K.index = 2 → x ∈ K.comap π → M₀ = K.comap π :=
        fun K hKidx hxK ↦ by
          let M := K.comap π
          have hMidx : M.index = 2 := Subgroup.index_comap_of_surjective _ hπ_surj ▸ hKidx
          have hMcard : Nat.card M = 8 := card_of_idx (by decide) hMidx (by rw [hcard]; decide)
          have hNM : N ≤ M := fun y hy ↦ by
            change π y ∈ K; rw [MonoidHom.mem_ker.mp hy]; exact K.one_mem
          have hNcard4 : Nat.card N = 4 := by rw [hNcard]; decide
          have hd1 : 4 ∣ Nat.card (M₀ ⊓ M : Subgroup G) :=
            hNcard4 ▸ Subgroup.card_dvd_of_le (le_inf hNM₀ hNM)
          have hd2 : Nat.card (M₀ ⊓ M : Subgroup G) ∣ 8 :=
            hM₀card ▸ Subgroup.card_dvd_of_le inf_le_left
          have hne4 : Nat.card (M₀ ⊓ M : Subgroup G) ≠ 4 := fun h4 ↦ hxN <|
            (Subgroup.eq_of_le_of_card_ge (le_inf hNM₀ hNM) (hNcard4 ▸ h4.le)).symm ▸ ⟨hxM₀, hxK⟩
          have h8 : Nat.card (M₀ ⊓ M : Subgroup G) = 8 := by
            have := Nat.le_of_dvd (by decide) hd2; obtain ⟨k, hk⟩ := hd1
            have := Nat.card_pos (α := (M₀ ⊓ M : Subgroup G)); omega
          exact (Subgroup.eq_of_le_of_card_ge inf_le_left (hM₀card ▸ h8.ge)).symm.trans
            (Subgroup.eq_of_le_of_card_ge inf_le_right (hMcard ▸ h8.ge))
      have hcomm_or : IsMulCommutative M₁ ∨ IsMulCommutative M₂ ∨ IsMulCommutative M₃ := by
        rcases hV4_tri (π x) with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
        · exact absurd (MonoidHom.mem_ker.mpr h1) hxN
        · refine Or.inl ?_; change IsMulCommutative (K₁.comap π)
          rw [← hmem_eq K₁ hK₁idx h1]; exact hM₀comm
        · refine Or.inr (Or.inl ?_); change IsMulCommutative (K₂.comap π)
          rw [← hmem_eq K₂ hK₂idx h2]; exact hM₀comm
        · refine Or.inr (Or.inr ?_); change IsMulCommutative (K₃.comap π)
          rw [← hmem_eq K₃ hK₃idx h3]; exact hM₀comm
      have h1 := (hM_bound K₁ hK₁idx).2 rfl; have h2 := (hM_bound K₂ hK₂idx).2 rfl
      have h3 := (hM_bound K₃ hK₃idx).2 rfl
      dsimp only [M₁, M₂, M₃] at hcov3 hcomm_or
      have hN3_4 : 3 * Monoid.elementOrderSum N = 33 := by rw [hN3]; norm_num
      have h165 : 3 * Monoid.elementOrderSum G ≤ 165 := by
        rcases hcomm_or with hc | hc | hc
        · have := h1.2 hc; omega
        · have := h2.2 hc; omega
        · have := h3.2 hc; omega
      have h171 : Nat.cyclicElementOrderSum (2 ^ 4) = 171 := by
        have h := Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow 4; omega
      omega
    · have h1 := (hM_bound K₁ hK₁idx).1 (by omega)
      have h2 := (hM_bound K₂ hK₂idx).1 (by omega)
      have h3 := (hM_bound K₃ hK₃idx).1 (by omega)
      dsimp only [M₁, M₂, M₃] at hcov3
      have hcyc3 : 3 * Nat.cyclicElementOrderSum (2 ^ n) = 16 * 2 ^ (2 * n - 3) + 1 := by
        rw [Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow n,
          show 16 * 2 ^ (2 * n - 3) = 2 ^ (2 * n + 1) by
            rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega]
      have h2m : 2 ^ (2 * (n - 1)) = 2 * 2 ^ (2 * n - 3) := by rw [← pow_succ']; congr 1; omega
      rw [h2m] at h1 h2 h3
      have hX : 128 ≤ 2 ^ (2 * n - 3) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 7 ≤ 2 * n - 3)
      omega
  · have hord_le : ∀ g : G, orderOf g ≤ if g ∈ N then 2 ^ (n - 3) else 2 ^ (n - 2) := fun g ↦ by
      by_cases hgN : g ∈ N
      · obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (hNcard ▸ Subgroup.orderOf_dvd_natCard N hgN)
        have hne : k ≠ n - 2 := fun h ↦ hNcyc <| isCyclic_iff_exists_orderOf_eq_natCard.mpr
          ⟨⟨g, hgN⟩, by rw [← Subgroup.orderOf_coe (⟨g, hgN⟩ : N), hk, h, hNcard]⟩
        have hite : (if g ∈ N then 2 ^ (n - 3) else 2 ^ (n - 2)) = 2 ^ (n - 3) := by simp [hgN]
        rw [hite, hk]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · have hite : (if g ∈ N then 2 ^ (n - 3) else 2 ^ (n - 2)) = 2 ^ (n - 2) := by simp [hgN]
        rw [hite]
        exact Nat.le_of_dvd (pow_pos (by decide) _) (hord_dvd g)
    have hN_card_f : (Finset.univ.filter (· ∈ N)).card = 2 ^ (n - 2) := by
      rw [← hNcard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum_le : Monoid.elementOrderSum G ≤ 7 * 2 ^ (2 * n - 5) := by
      have hsplit : ∑ g : G, (if g ∈ N then 2 ^ (n - 3) else 2 ^ (n - 2)) =
          (Finset.univ.filter (· ∈ N)).card * 2 ^ (n - 3) +
            (Finset.univ.filter (· ∉ N)).card * 2 ^ (n - 2) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ N))
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, hN_card_f] at hadd
      have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
        rw [mul_comm, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
      have h2m : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
      have hsumG := (Monoid.elementOrderSum_eq_sum G).symm ▸ Finset.sum_le_sum fun g _ ↦ hord_le g
      rw [hsplit, hN_card_f] at hsumG
      have hnN : (Finset.univ.filter (· ∉ N)).card = 3 * 2 ^ (n - 2) := by omega
      rw [hnN, h2m] at hsumG
      rw [show 2 ^ (2 * n - 5) = 2 * (2 ^ (n - 3) * 2 ^ (n - 3)) by
        rw [← pow_add, ← pow_succ']; congr 1; omega]; linarith
    have hcyc3 : 3 * Nat.cyclicElementOrderSum (2 ^ n) = 64 * 2 ^ (2 * n - 5) + 1 := by
      rw [Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow n,
        show 64 * 2 ^ (2 * n - 5) = 2 ^ (2 * n + 1) by
          rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add]; congr 1; omega]
    omega

/-- **Lemma 6** (`\label{Liv}`, `Largesum.tex:524-542`): every nontrivial finite $2$-group $G$
containing no cyclic subgroup of index $2$ satisfies $\psi'(G) < 1/3$, unless
$G \simeq^* C_2 \times C_2 \times C_2$, in which case $\psi'(G) = 15 / 43$. -/
theorem lemma6_two_group_no_index_two {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (h2 : IsPGroup 2 G) (hno2 : ∀ C : Subgroup G, IsCyclic C → C.index ≠ 2) :
    Group.normalizedElementOrderSum G < 1 / 3 ∨
      (Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2)) ∧ Group.normalizedElementOrderSum G = 15 / 43) := by
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp h2
  have hn1 : 1 ≤ n := by
    by_contra h0; have h1 := Finite.one_lt_card (α := G)
    rw [hcard, show n = 0 by omega, pow_zero] at h1; omega
  have h2n_s : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn1]
  have hno_cyc : ∀ g : G, orderOf g ≠ 2 ^ (n - 1) ∧ orderOf g ≠ 2 ^ n := fun g ↦ ⟨fun h ↦ by
    have hm := (Subgroup.zpowers g).card_mul_index; rw [Nat.card_zpowers, h, hcard, h2n_s] at hm
    exact hno2 _ inferInstance (Nat.mul_left_cancel (pow_pos (by decide) _) hm), fun h ↦ by
    have : IsCyclic G := isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g, by rw [h, hcard]⟩
    obtain ⟨C, hC⟩ := exists_subgroup_card_eq_of_isCyclic (C := G)
      (d := 2 ^ (n - 1)) ⟨2, by rw [hcard, h2n_s]⟩
    have hm := C.card_mul_index; rw [hC, hcard, h2n_s] at hm
    exact hno2 C inferInstance (Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) _) hm)⟩
  have hnc : ¬ IsCyclic G := fun hcyc ↦ by
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    exact (hno_cyc g).2 (hg.trans hcard)
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hne1 : n ≠ 1 := fun h1 ↦
      hno2 ⊥ inferInstance (by rw [Subgroup.index_bot, hcard, h1, pow_one])
    have hn2 : n = 2 := by omega
    obtain ⟨g, hg1⟩ := exists_ne (1 : G)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ orderOf_dvd_natCard g)
    have hk0 : k ≠ 0 := fun h0 ↦ hg1 (orderOf_eq_one_iff.mp (by rw [hk, h0, pow_zero]))
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;>
      [exact (hno_cyc g).1 (by simp [hk, hn2]); exact (hno_cyc g).2 (by simp [hk, hn2])]
  have hord_dvd : ∀ g : G, orderOf g ∣ 2 ^ (n - 2) := fun g ↦ by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ orderOf_dvd_natCard g)
    have hkne : k ≠ n - 1 ∧ k ≠ n :=
      ⟨fun h ↦ (hno_cyc g).1 (hk.trans (by rw [h])), fun h ↦ (hno_cyc g).2 (hk.trans (by rw [h]))⟩
    rw [hk]; exact Nat.pow_dvd_pow 2 (by omega)
  rcases eq_or_lt_of_le hn3 with rfl | hn4
  · exact Or.inr (lemma6_order_eight hcard hord_dvd)
  · exact Or.inl (lemma6_order_ge_sixteen h2 hno2 hcard hnc hn4 hord_dvd)

end Lemma6

end Papers.arxiv_2610_27846
