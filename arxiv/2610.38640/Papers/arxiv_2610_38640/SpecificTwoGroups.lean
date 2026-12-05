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

public import Papers.arxiv_2610_38640.SchurMultiplier
public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import PaperLib.GroupTheory.PGroup.CyclicMaximal
public import TauCeti.GroupTheory.Transfer.Basic

import TauCeti.Data.ZMod.Two

/-!
# Sections 3–4: Specific Two-Groups, Schur Multipliers, and Transfer Kernels

Formalization of group-theoretic results supporting Sections 3–4 of Franz Lemmermeyer's
*"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`):
* Transfer homomorphism and index-2 formulas (`verHom`, `verHom_of_mem_of_index_eq_two`,
  `verHom_of_notMem_of_index_eq_two`).
* Vanishing of $M(G)$ for $M_{2^n}$, $Q_{2^k}$, and $\mathrm{SD}_k$, and $M(D_{2^k}) \simeq+
  \mathbb{Z}/2\mathbb{Z}$ via Lemma 1.
* Index-$2$ transfer kernels for $C_2 \times C_2$ ($4$), $Q_8$ ($2$), and $M_{2^n}$ ($2$).
-/

public section

namespace Papers.arxiv_2610_38640

open Subgroup
open scoped commutatorElement

universe u

/-! ## 1. The Transfer Homomorphism and Index-2 Evaluation Formulas -/

section Transfer

/-- The group-theoretic transfer homomorphism $\mathrm{Ver} : G^{\mathrm{ab}} \to H^{\mathrm{ab}}$
for a finite-index subgroup $H \le G$. -/
@[expose] noncomputable def verHom {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Group.Abelianization G →* Group.Abelianization H :=
  Group.Abelianization.lift (Group.Abelianization.of : H →* Group.Abelianization H).transfer

/-- Definitional unfolding of `verHom`. -/
theorem verHom_def {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    verHom H =
      Group.Abelianization.lift (Group.Abelianization.of : H →* Group.Abelianization H).transfer :=
  rfl

/-- Evaluation of `verHom H` on `Abelianization.of g`. -/
@[simp, grind =]
theorem verHom_of {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] (g : G) :
    verHom H (Group.Abelianization.of g) =
      (Group.Abelianization.of : H →* Group.Abelianization H).transfer g :=
  Group.Abelianization.lift_apply_of _ g

private lemma exists_notMem_of_index_eq_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) : ∃ t : G, t ∉ H := by
  by_contra h; push Not at h
  rw [(eq_top_iff.mpr fun x _ ↦ h x : H = ⊤), index_top] at hH; omega

private lemma bijective_bool_coset_of_index_eq_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) {t : G} (ht : t ∉ H) :
    Function.Bijective (fun b : Bool ↦ ((if b then t else 1 : G) : G ⧸ H)) := by
  have _ : H.FiniteIndex := ⟨by rw [hH]; decide⟩
  let _ : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_,
    by rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, ← index_eq_card, hH]⟩
  cases a <;> cases b <;> try rfl
  exacts [absurd (by simpa using QuotientGroup.eq.mp hab.symm) ht,
    absurd (by simpa using QuotientGroup.eq.mp hab) ht]

/-- Evaluating `verHom H` on `h ∈ H` for an index-$2$ subgroup $H \le G$ with $t \notin H$:
$\mathrm{Ver}_H(\bar{h}) = \overline{h \cdot t^{-1} h t}$. -/
theorem verHom_of_mem_of_index_eq_two {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]
    (hH : H.index = 2) {t : G} (ht : t ∉ H) {h : G} (hh : h ∈ H) :
    verHom H (Group.Abelianization.of h) = Group.Abelianization.of
      (⟨h, hh⟩ * ⟨t⁻¹ * h * t, (normal_of_index_eq_two hH).conj_mem' h hh t⟩) := by
  let f : Bool → G := fun b ↦ if b then t else 1
  have hπ : ∀ b : Bool, (f b : G ⧸ H) = (h * f b : G) := fun b ↦ QuotientGroup.eq.mpr <| by
    cases b; · simpa [f] using H.inv_mem hh
    · simpa [f, mul_assoc] using (normal_of_index_eq_two hH).conj_mem' h hh t
  rw [verHom_of,
    MonoidHom.transfer_eq_prod_of_bijective (Group.Abelianization.of : H →* Group.Abelianization H)
    f (bijective_bool_coset_of_index_eq_two hH ht) h id hπ, Fintype.prod_bool]
  simp only [id_eq, f, ↓reduceIte, Bool.false_eq_true, inv_one, one_mul, mul_one, ← mul_assoc]
  rw [mul_comm (Group.Abelianization.of _), ← map_mul]

/-- Evaluating `verHom H` on `g ∉ H` for an index-$2$ subgroup $H \le G$:
$\mathrm{Ver}_H(\bar{g}) = \overline{g^2}$. -/
theorem verHom_of_notMem_of_index_eq_two {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]
    (hH : H.index = 2) {g : G} (hg : g ∉ H) :
    verHom H (Group.Abelianization.of g) =
      Group.Abelianization.of ⟨g ^ 2,
        sq g ▸ (mul_mem_iff_of_index_two hH).mpr (iff_of_false hg hg)⟩ := by
  let f : Bool → G := fun b ↦ if b then g else 1
  have hsq : g ^ 2 ∈ H := sq g ▸ (mul_mem_iff_of_index_two hH).mpr (iff_of_false hg hg)
  have hπ : ∀ b : Bool, (f (!b) : G ⧸ H) = (g * f b : G) := fun b ↦ by
    cases b; · simp [f]
    · exact QuotientGroup.eq.mpr (by simpa [f, ← sq] using hsq)
  rw [verHom_of,
    MonoidHom.transfer_eq_prod_of_bijective (Group.Abelianization.of : H →* Group.Abelianization H)
    f (bijective_bool_coset_of_index_eq_two hH hg) g (!·) hπ, Fintype.prod_bool]
  simp only [Bool.not_true, Bool.not_false, f, ↓reduceIte, Bool.false_eq_true, inv_one, one_mul,
    mul_one, ← sq, inv_mul_cancel, show (⟨(1 : G), H.one_mem⟩ : H) = 1 from rfl, map_one]

/-- When $G$ is commutative and $[G : H] = 2$, `verHom H` is the squaring map on
$G^{\mathrm{ab}}$. -/
theorem verHom_of_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    {H : Subgroup G} [H.FiniteIndex] (hH : H.index = 2) (g : G) :
    verHom H (Group.Abelianization.of g) = Group.Abelianization.of
      ⟨g ^ 2, by have _ := normal_of_index_eq_two hH; exact hH ▸ H.pow_index_mem g⟩ := by
  by_cases hg : g ∈ H
  · obtain ⟨t, ht⟩ := exists_notMem_of_index_eq_two hH
    rw [verHom_of_mem_of_index_eq_two hH ht hg]; congr 1; apply Subtype.ext
    change g * (t⁻¹ * g * t) = g ^ 2; rw [mul_comm' t⁻¹ g, mul_assoc, inv_mul_cancel, mul_one, sq]
  · exact verHom_of_notMem_of_index_eq_two hH hg

end Transfer

/-! ## 2. Shared Cyclic-Commutator and Stem-Extension Helpers -/

section StemHelpers

private lemma commute_of_mem_center {G : Type*} [Group G] {z : G} (hz : z ∈ center G) (g : G) :
    Commute g z := mem_center_iff.mp hz g

private lemma conj_eq_of_mem_center {G : Type*} [Group G] {z : G} (hz : z ∈ center G) (g : G) :
    g * z * g⁻¹ = z := by rw [(commute_of_mem_center hz g).eq, mul_inv_cancel_right]

private lemma conj_by_center_eq {G : Type*} [Group G] {z : G} (hz : z ∈ center G) (g : G) :
    z * g * z⁻¹ = g := by rw [(commute_of_mem_center hz g).symm.eq, mul_inv_cancel_right]

private lemma isMulCommutative_of_closure_pair {G : Type*} [Group G] {u v : G}
    (hgen : closure ({u, v} : Set G) = ⊤) (hcomm : Commute u v) : IsMulCommutative G := by
  have mem_cen {x : G} (hx : Commute x u ∧ Commute x v) : x ∈ center G :=
    mem_center_iff.mpr fun y ↦ (mem_centralizer_iff.mp ((closure_le (centralizer {x})).mpr
      (by rintro _ (rfl | rfl) _ rfl; exacts [hx.1.eq, hx.2.eq]) (hgen ▸ mem_top y)) x rfl).symm
  have htop : center G = ⊤ := eq_top_iff.mpr <| hgen ▸ (closure_le _).mpr <| by
    rintro _ (rfl | rfl); exacts [mem_cen ⟨.refl _, hcomm⟩, mem_cen ⟨hcomm.symm, .refl _⟩]
  exact ⟨⟨fun a b ↦ mem_center_iff.mp (htop ▸ mem_top b) a⟩⟩

private lemma commutator_eq_zpowers_of_conj {Γ : Type*} [Group Γ] {a x c : Γ}
    (hgen : closure ({a, x} : Set Γ) = ⊤) (hc : c = ⁅x, a⁆)
    (ha : a * c * a⁻¹ = c) (hx : x * c * x⁻¹ = c⁻¹) :
    commutator Γ = zpowers c ∧ ∀ w ∈ center Γ ⊓ commutator Γ, w ^ 2 = 1 := by
  let N := zpowers c
  have hconj (g : Γ) (k : ℤ) : g * c ^ k * g⁻¹ = (g * c * g⁻¹) ^ k := by
    simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj g) c k
  have hfwd {g : Γ} (hg : g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) {n : Γ} (hn : n ∈ N) :
      g * n * g⁻¹ ∈ N := by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hn
    rw [hconj g k]; exact zpow_mem (hg.elim (fun e ↦ by rw [e]; exact mem_zpowers c)
      (fun e ↦ by rw [e]; exact inv_mem (mem_zpowers c))) k
  have hnorm {g : Γ} (hg : g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) :
      g ∈ normalizer (N : Set Γ) := mem_normalizer_iff.mpr fun n ↦ ⟨hfwd hg, fun hn ↦ by
    have hinv : g⁻¹ * c * (g⁻¹)⁻¹ = c ∨ g⁻¹ * c * (g⁻¹)⁻¹ = c⁻¹ := hg.imp
      (fun e ↦ by nth_rw 1 [← e]; group) (fun e ↦ by nth_rw 1 [← inv_inv c, ← e]; group)
    exact (show g⁻¹ * (g * n * g⁻¹) * (g⁻¹)⁻¹ = n by group) ▸ hfwd hinv hn⟩
  have hN_norm : N.Normal := ⟨fun n hn g ↦ (mem_normalizer_iff.mp ((closure_le _).mpr
    (by rintro _ (rfl | rfl); exacts [hnorm (.inl ha), hnorm (.inr hx)])
    (hgen ▸ mem_top g)) n).mp hn⟩
  let q := QuotientGroup.mk' N
  have _ : IsMulCommutative (Γ ⧸ N) := isMulCommutative_of_closure_pair (u := q x) (v := q a)
    (by rw [← Set.image_pair, ← MonoidHom.map_closure, Set.pair_comm, hgen,
      map_top_of_surjective q (QuotientGroup.mk'_surjective N)])
    (commutatorElement_eq_one_iff_commute.mp (by
      rw [← map_commutatorElement, ← hc]
      exact (QuotientGroup.eq_one_iff c).mpr (mem_zpowers c)))
  have hcomm_eq : commutator Γ = N := le_antisymm
    ((QuotientGroup.ker_mk' N).symm ▸ Group.Abelianization.commutator_le_ker q)
    (zpowers_le.mpr (hc ▸ commutator_mem_commutator (mem_top _) (mem_top _)))
  refine ⟨hcomm_eq, fun w ⟨hw_cen, hw_comm⟩ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (hcomm_eq ▸ hw_comm); rw [sq]
  nth_rw 2 [(conj_eq_of_mem_center hw_cen x).symm.trans (by rw [hconj x j, hx, inv_zpow])]
  exact mul_inv_cancel _

private lemma ker_eq_bot_of_isStemExtension_of_natCard_commutator_le {Γ G : Type*} [Group Γ]
    [Group G] [Finite G] {p : Γ →* G} (hp : p.IsStemExtension)
    (hle : Nat.card ↥(commutator Γ) ≤ Nat.card ↥(commutator G)) : p.ker = ⊥ := by
  have _ := hp.finite'; have hmap := _root_.map_commutator_of_surjective hp.surjective
  let pC : commutator Γ →* commutator G :=
    (p.comp (_root_.commutator Γ).subtype).codRestrict (commutator G) fun y ↦
      hmap ▸ mem_map_of_mem p y.2
  have hcard : Nat.card ↥p.ker * Nat.card ↥(commutator G) = Nat.card ↥(commutator Γ) := by
    have hmul := pC.ker.card_mul_index
    rwa [index_ker, MonoidHom.range_eq_top.mpr (fun ⟨_, hg⟩ ↦ by
      obtain ⟨y, hy, rfl⟩ := hmap ▸ hg; exact ⟨⟨y, hy⟩, rfl⟩), card_top, Nat.card_congr
      (((MulEquiv.subgroupCongr (by ext y; simp [pC, mem_subgroupOf, MonoidHom.mem_ker] :
        pC.ker = p.ker.subgroupOf (commutator Γ))).trans
        (subgroupOfEquivOfLe hp.ker_le_commutator)).toEquiv)] at hmul
  have _ : Subsingleton ↥p.ker := (Nat.card_eq_one_iff_unique.mp
    (le_antisymm (by have := Nat.card_pos (α := ↥(commutator G)); nlinarith) Nat.card_pos)).1
  exact eq_bot_iff.mpr fun w hw ↦
    mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : ↥p.ker) 1))

private lemma subsingleton_schurMultiplier_of_forall_stem_ker_eq_bot {G : Type u} [Group G]
    (hstem : ∀ (Γ : Type u) [Group Γ] (p : Γ →* G), p.IsStemExtension → p.ker = ⊥) :
    Subsingleton (Group.SchurMultiplier G) := by
  obtain ⟨D, _, q, hq_stem, ⟨e⟩⟩ := exists_schurCover_mulEquiv G
  have _ : Subsingleton ↥q.ker := ⟨fun a b ↦ Subtype.ext
    ((mem_bot.mp (hstem D q hq_stem ▸ a.2)).trans (mem_bot.mp (hstem D q hq_stem ▸ b.2)).symm)⟩
  exact (Multiplicative.ofAdd.trans e.toEquiv).injective.subsingleton

private lemma closure_a_s_eq_top_splitMetacyclic_two {m : ℕ} {u : (ZMod m)ˣ} (hu : u ^ 2 = 1) :
    closure ({SplitMetacyclicGroup.a m 2 u hu, SplitMetacyclicGroup.s m 2 u hu} :
      Set (SplitMetacyclicGroup m 2 u hu)) = ⊤ := by
  rw [eq_top_iff]; intro g _; let a := SplitMetacyclicGroup.a m 2 u hu
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g.left)
  have hinl : SemidirectProduct.inl g.left ∈ closure ({a, SplitMetacyclicGroup.s m 2 u hu} :
      Set _) := (by dsimp only [a]; rw [SplitMetacyclicGroup.a_def, ← map_zpow, ← ofAdd_zsmul,
    zsmul_eq_mul, mul_one, hz, ofAdd_toAdd] : a ^ z = SemidirectProduct.inl g.left) ▸
    zpow_mem (subset_closure (by simp)) z
  refine (SemidirectProduct.ext (by simp) (by simp) :
    g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) ▸ mul_mem hinl ?_
  rcases g.right.eq_one_or_eq_ofAdd_one with h | h <;> rw [h]
  exacts [by rw [map_one]; exact one_mem _, subset_closure (by simp [SplitMetacyclicGroup.s_def])]

private lemma splitMetacyclic_s_sq {m : ℕ} {u : (ZMod m)ˣ} (hu : u ^ 2 = 1) :
    (SplitMetacyclicGroup.s m 2 u hu) ^ 2 = 1 := by
  rw [SplitMetacyclicGroup.s_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, ofAdd_zero, map_one]

private lemma splitMetacyclic_a_pow {m : ℕ} {u : (ZMod m)ˣ} (hu : u ^ 2 = 1) :
    (SplitMetacyclicGroup.a m 2 u hu) ^ m = 1 := by
  rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
    ZMod.natCast_self, ofAdd_zero, map_one]

private lemma stem_splitMetacyclic_commutator {m : ℕ} {u : (ZMod m)ˣ} {hu : u ^ 2 = 1}
    {Γ : Type*} [Group Γ] {p : Γ →* SplitMetacyclicGroup m 2 u hu} (hp : p.IsStemExtension)
    {r : ℕ} (hsa : ⁅SplitMetacyclicGroup.s m 2 u hu, SplitMetacyclicGroup.a m 2 u hu⁆ =
      SplitMetacyclicGroup.a m 2 u hu ^ r) {a' s' : Γ}
    (ha' : p a' = SplitMetacyclicGroup.a m 2 u hu) (hs' : p s' = SplitMetacyclicGroup.s m 2 u hu) :
    (a' ^ r)⁻¹ * ⁅s', a'⁆ ∈ p.ker ∧ Commute a' ⁅s', a'⁆ ∧ s' * a' * s'⁻¹ = a' * ⁅s', a'⁆ ∧
      s' * ⁅s', a'⁆ * s'⁻¹ = ⁅s', a'⁆⁻¹ ∧ commutator Γ = zpowers ⁅s', a'⁆ ∧
      ∀ w ∈ center Γ ⊓ commutator Γ, w ^ 2 = 1 := by
  have hgen : closure ({a', s'} : Set Γ) = ⊤ := closure_lifts_eq_top_of_isStemExtension hp (by
    rw [show p '' ({a', s'} : Set Γ) = {SplitMetacyclicGroup.a m 2 u hu,
      SplitMetacyclicGroup.s m 2 u hu} from by ext g; simp [ha', hs']]
    exact closure_a_s_eq_top_splitMetacyclic_two hu)
  let c : Γ := ⁅s', a'⁆; let z : Γ := (a' ^ r)⁻¹ * c
  have hz_ker : z ∈ p.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, ha',
    map_commutatorElement, hs', ha', hsa, inv_mul_cancel]
  have hcomm_ac : Commute a' c := show c = a' ^ r * z by dsimp only [z]; group ▸
    (Commute.pow_right (.refl a') _).mul_right
      (commute_of_mem_center (hp.ker_le_center hz_ker) a')
  have hconj_sa : s' * a' * s'⁻¹ = a' * c := by
    rw [show s' * a' * s'⁻¹ = ⁅s', a'⁆ * a' by rw [commutatorElement_def]; group, hcomm_ac.eq.symm]
  have hs2_cen : s' ^ 2 ∈ center Γ :=
    hp.ker_le_center (by rw [MonoidHom.mem_ker, map_pow, hs']; exact splitMetacyclic_s_sq hu)
  have hconj_sc : s' * c * s'⁻¹ = c⁻¹ := eq_inv_of_mul_eq_one_right <| mul_left_cancel <| by
    have hcalc : s' ^ 2 * a' * (s' ^ 2)⁻¹ = a' * c * (s' * c * s'⁻¹) := by
      rw [show s' ^ 2 * a' * (s' ^ 2)⁻¹ = s' * (s' * a' * s'⁻¹) * s'⁻¹ by rw [sq]; group, hconj_sa,
        show s' * (a' * c) * s'⁻¹ = (s' * a' * s'⁻¹) * (s' * c * s'⁻¹) by group, hconj_sa]
    rw [← mul_assoc, ← hcalc, conj_by_center_eq hs2_cen a', mul_one]
  exact ⟨hz_ker, hcomm_ac, hconj_sa, hconj_sc, commutator_eq_zpowers_of_conj hgen rfl
    (by rw [hcomm_ac.eq, mul_inv_cancel_right]) hconj_sc⟩

private lemma gcd_two_pow_add_two {k : ℕ} (hk : 1 ≤ k) :
    Nat.gcd (2 ^ (k + 2)) (2 + 2 ^ (k + 1)) = 2 := by
  have hodd : Odd (1 + 2 ^ k) := ⟨2 ^ (k - 1), by
    rw [← pow_succ' 2 (k - 1), show k - 1 + 1 = k by omega]; ring⟩
  rw [pow_succ' 2 (k + 1), show 2 + 2 ^ (k + 1) = 2 * (1 + 2 ^ k) by rw [pow_succ' 2 k]; ring,
    Nat.gcd_mul_left, (hodd.coprime_two_right.symm.pow_left _).gcd_eq_one, mul_one]

end StemHelpers

/-! ## 3. Schur Multipliers of $M_{2^n}$, $Q_{2^k}$, $D_{2^k}$, and $\mathrm{SD}_k$ -/

section ModularSchurMultiplier

private abbrev modA (k : ℕ) : ModularMaximalCyclicGroup 2 k := SplitMetacyclicGroup.a _ _ _ _
private abbrev modS (k : ℕ) : ModularMaximalCyclicGroup 2 k := SplitMetacyclicGroup.s _ _ _ _

private lemma modular_commutator_s_a {k : ℕ} :
    ⁅modS k, modA k⁆ = (modA k) ^ (2 ^ (k + 1)) := by
  dsimp only [modS, modA]; rw [SplitMetacyclicGroup.a_def,
    SplitMetacyclicGroup.commutatorElement_s_inl, ModularMaximalCyclicGroup.val_scaleUnit,
    add_sub_cancel_left, mul_one, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  congr 2; push_cast; rfl

/-- For every $k \ge 1$, every stem central extension of `ModularMaximalCyclicGroup 2 k` is
trivial (has trivial kernel). -/
theorem ker_eq_bot_of_isStemExtension_modular {k : ℕ} (hk : 1 ≤ k) {Γ : Type*} [Group Γ]
    {p : Γ →* ModularMaximalCyclicGroup 2 k} (hp : p.IsStemExtension) : p.ker = ⊥ := by
  obtain ⟨a', ha'⟩ := hp.surjective (modA k); obtain ⟨s', hs'⟩ := hp.surjective (modS k)
  obtain ⟨hz_ker, hcomm_ac, hconj_sa, hconj_sc, hcomm_eq, _⟩ :=
    stem_splitMetacyclic_commutator hp modular_commutator_s_a ha' hs'
  let c : Γ := ⁅s', a'⁆; let z : Γ := (a' ^ (2 ^ (k + 1)))⁻¹ * c
  have hz_cen := hp.ker_le_center hz_ker; have hc_eq : c = a' ^ (2 ^ (k + 1)) * z := by
    dsimp only [z]; group
  have hc_pow1 : c ^ (2 + 2 ^ (k + 1)) = 1 := by
    rw [pow_add, pow_two, mul_assoc, ← hconj_sc.symm.trans (show s' * c * s'⁻¹ =
      c * c ^ (2 ^ (k + 1)) by rw [show s' * c * s'⁻¹ = (s' * a' ^ (2 ^ (k + 1)) * s'⁻¹) *
        (s' * z * s'⁻¹) by nth_rw 1 [hc_eq]; group, ← conj_pow, hconj_sa, hcomm_ac.mul_pow,
        conj_eq_of_mem_center hz_cen s', mul_assoc,
        (commute_of_mem_center hz_cen _).eq, ← mul_assoc, ← hc_eq]), mul_inv_cancel]
  have ha_cen : a' ^ (2 ^ (k + 2)) ∈ center Γ := hp.ker_le_center
    (by rw [MonoidHom.mem_ker, map_pow, ha']; exact splitMetacyclic_a_pow _)
  have hc_pow2 : c ^ (2 ^ (k + 2)) = 1 := mul_left_cancel (((by rw [← conj_pow, hconj_sa,
    hcomm_ac.mul_pow] : s' * a' ^ (2 ^ (k + 2)) * s'⁻¹ = a' ^ (2 ^ (k + 2)) *
    c ^ (2 ^ (k + 2))).symm.trans (conj_eq_of_mem_center ha_cen s')).trans (mul_one _).symm)
  refine ker_eq_bot_of_isStemExtension_of_natCard_commutator_le hp ?_
  rw [hcomm_eq, Nat.card_zpowers, ModularMaximalCyclicGroup.natCard_commutator Nat.prime_two k]
  exact Nat.le_of_dvd (by decide) <| orderOf_dvd_of_pow_eq_one <| orderOf_dvd_iff_pow_eq_one.mp <|
    (gcd_two_pow_add_two hk) ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hc_pow2)
      (orderOf_dvd_of_pow_eq_one hc_pow1)

/-- For every $k \ge 1$, the Schur multiplier of `ModularMaximalCyclicGroup 2 k` is trivial. -/
theorem subsingleton_schurMultiplier_modular {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (Group.SchurMultiplier (ModularMaximalCyclicGroup 2 k)) :=
  subsingleton_schurMultiplier_of_forall_stem_ker_eq_bot
    fun _ _ _ hp ↦ ker_eq_bot_of_isStemExtension_modular hk hp

/-- For every $k \ge 1$, $|M(\mathrm{Mod}_{2, k})| = 1$. -/
theorem natCard_schurMultiplier_modular {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Group.SchurMultiplier (ModularMaximalCyclicGroup 2 k)) = 1 :=
  have _ := subsingleton_schurMultiplier_modular hk; Nat.card_unique

/-- For every $n \ge 4$, the Schur multiplier of $M_{2^n} = \mathrm{Mod}_{2, n-3}$ is trivial. -/
theorem subsingleton_schurMultiplier_modular_two_pow {n : ℕ} (hn : 4 ≤ n) :
    Subsingleton (Group.SchurMultiplier (ModularMaximalCyclicGroup 2 (n - 3))) :=
  subsingleton_schurMultiplier_modular (by omega)

/-- For every $n \ge 4$, $|M(M_{2^n})| = 1$. -/
theorem natCard_schurMultiplier_modular_two_pow {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (Group.SchurMultiplier (ModularMaximalCyclicGroup 2 (n - 3))) = 1 :=
  natCard_schurMultiplier_modular (by omega)

end ModularSchurMultiplier

section QuaternionAndDihedralSchurMultiplier

open QuaternionGroup (a xa)

private lemma closure_a_xa_eq_top_quaternion {n : ℕ} (hn : 0 < n) :
    closure ({a 1, xa 0} : Set (QuaternionGroup n)) = ⊤ := by
  have _ : NeZero (2 * n) := ⟨by omega⟩; rw [eq_top_iff]; intro g _
  have ha : (a 1 : QuaternionGroup n) ∈ closure ({a 1, xa 0} : Set _) := subset_closure (by simp)
  have hpow (i : ZMod (2 * n)) : (a 1 : QuaternionGroup n) ^ i.val = a i := by
    rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
  rcases g with i | i
  · exact hpow i ▸ pow_mem ha _
  · exact (by rw [hpow i, QuaternionGroup.xa_mul_a, zero_add] :
      (xa 0 : QuaternionGroup n) * (a 1 : QuaternionGroup n) ^ i.val = xa i) ▸
      mul_mem (subset_closure (by simp)) (pow_mem ha _)

/-- For every $k \ge 1$, the derived subgroup $[Q_{2^k}, Q_{2^k}]$ has cardinality $2^k$. -/
theorem natCard_commutator_quaternion_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (commutator (QuaternionGroup (2 ^ k))) = 2 ^ k := by
  have _ := QuaternionGroup.isKleinFour_abelianization_of_even
    (even_two.pow_of_ne_zero (by omega : k ≠ 0))
  have hmul := (commutator (QuaternionGroup (2 ^ k))).card_mul_index
  rw [show (commutator (QuaternionGroup (2 ^ k))).index = 4 from
    IsKleinFour.card_four (G := Group.Abelianization (QuaternionGroup (2 ^ k))),
    QuaternionGroup.nat_card] at hmul; omega

/-- For every $k \ge 1$, every stem central extension of `QuaternionGroup (2 ^ k)` has trivial
kernel. -/
theorem ker_eq_bot_of_isStemExtension_quaternion {k : ℕ} (hk : 1 ≤ k) {Γ : Type*} [Group Γ]
    {p : Γ →* QuaternionGroup (2 ^ k)} (hp : p.IsStemExtension) : p.ker = ⊥ := by
  let m := 2 ^ k; have hm0 : 0 < m := pow_pos (by decide) k
  obtain ⟨a', ha'⟩ := hp.surjective (a 1 : QuaternionGroup m)
  obtain ⟨x', hx'⟩ := hp.surjective (xa 0 : QuaternionGroup m)
  have hgen : closure ({a', x'} : Set Γ) = ⊤ := closure_lifts_eq_top_of_isStemExtension hp (by
    rw [show p '' ({a', x'} : Set Γ) = {a 1, xa 0} from by ext g; simp [ha', hx']]
    exact closure_a_xa_eq_top_quaternion hm0)
  let z : Γ := x' * a' * x'⁻¹ * a'; let c : Γ := ⁅x', a'⁆
  have hz_ker : z ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_mul, ha', hx',
      (mul_inv_eq_iff_eq_mul.mpr (by rw [inv_eq_of_mul_eq_one_right (by
        rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero]),
        QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa, zero_add, sub_neg_eq_add,
        zero_add]) : (xa 0 : QuaternionGroup m) * a 1 * (xa 0)⁻¹ = (a 1)⁻¹), inv_mul_cancel]
  have hz_cen := hp.ker_le_center hz_ker; have hxã : x' * a' * x'⁻¹ = z * a'⁻¹ := by
    dsimp only [z]; group
  have hc_eq : c = z * a'⁻¹ ^ 2 := by dsimp only [c]; rw [commutatorElement_def, hxã, mul_assoc, sq]
  have ha_conj_c : a' * c * a'⁻¹ = c := by
    rw [(hc_eq ▸ (commute_of_mem_center hz_cen a').mul_right
      ((Commute.refl a').inv_right.pow_right 2) : Commute a' c).eq, mul_inv_cancel_right]
  have hx_conj_c : x' * c * x'⁻¹ = c⁻¹ := by
    rw [show x' * c * x'⁻¹ = (x' * z * x'⁻¹) * (x' * a'⁻¹ * x'⁻¹) ^ 2 by
        rw [hc_eq, conj_pow]; group,
      conj_eq_of_mem_center hz_cen x', show x' * a'⁻¹ * x'⁻¹ = a' * z⁻¹ by
        rw [show x' * a'⁻¹ * x'⁻¹ = (x' * a' * x'⁻¹)⁻¹ by group, hxã]; group,
      (commute_of_mem_center (inv_mem hz_cen) a').mul_pow, ← mul_assoc,
      (commute_of_mem_center hz_cen (a' ^ 2)).symm.eq, hc_eq,
      show (z * a'⁻¹ ^ 2)⁻¹ = a' ^ 2 * z⁻¹ by rw [mul_inv_rev, ← inv_pow, inv_inv]]; group
  obtain ⟨hcomm_eq, hker_sq⟩ := commutator_eq_zpowers_of_conj hgen rfl ha_conj_c hx_conj_c
  have hz_pow_m : z ^ m = 1 := by
    rw [show m = 2 * 2 ^ (k - 1) by dsimp only [m]; rw [← pow_succ']; congr 1; omega,
      pow_mul, hker_sq z ⟨hz_cen, hp.ker_le_commutator hz_ker⟩, one_pow]
  let u : Γ := (a' ^ m)⁻¹ * x' ^ 2; have hx2_eq : x' ^ 2 = a' ^ m * u := by dsimp only [u]; group
  have hu_cen : u ∈ center Γ := hp.ker_le_center (by rw [MonoidHom.mem_ker, map_mul, map_inv,
    map_pow, map_pow, ha', hx', QuaternionGroup.xa_sq, QuaternionGroup.a_one_pow, inv_mul_cancel])
  have ha_pow_2m : a' ^ (2 * m) = 1 := by
    have hm_eq : a' ^ m = (a' ^ m)⁻¹ := mul_right_cancel <| hx2_eq.symm.trans <|
      (by group : x' ^ 2 = x' * (x' ^ 2) * x'⁻¹).trans <| by
        rw [hx2_eq, show x' * (a' ^ m * u) * x'⁻¹ = (x' * a' ^ m * x'⁻¹) * (x' * u * x'⁻¹) by
          group, ← conj_pow, hxã, conj_eq_of_mem_center hu_cen x',
          (commute_of_mem_center hz_cen a'⁻¹).symm.mul_pow, hz_pow_m, one_mul, inv_pow]
    rw [two_mul, pow_add]; nth_rw 2 [hm_eq]; exact mul_inv_cancel _
  refine ker_eq_bot_of_isStemExtension_of_natCard_commutator_le hp ?_
  rw [hcomm_eq, Nat.card_zpowers, natCard_commutator_quaternion_two_pow hk]
  exact Nat.le_of_dvd hm0 <| orderOf_dvd_of_pow_eq_one <| by
    change c ^ m = 1
    rw [hc_eq, (commute_of_mem_center hz_cen _).symm.mul_pow, hz_pow_m, one_mul, ← pow_mul,
      inv_pow, ha_pow_2m, inv_one]

/-- For every $k \ge 1$, the Schur multiplier of `QuaternionGroup (2 ^ k)` is trivial. -/
theorem subsingleton_schurMultiplier_quaternion {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (Group.SchurMultiplier (QuaternionGroup (2 ^ k))) :=
  subsingleton_schurMultiplier_of_forall_stem_ker_eq_bot
    fun _ _ _ hp ↦ ker_eq_bot_of_isStemExtension_quaternion hk hp

/-- For every $k \ge 1$, $|M(Q_{2^k})| = 1$. -/
theorem natCard_schurMultiplier_quaternion {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Group.SchurMultiplier (QuaternionGroup (2 ^ k))) = 1 :=
  have _ := subsingleton_schurMultiplier_quaternion hk; Nat.card_unique

/-- The Schur multiplier of $Q_8 = \mathrm{QuaternionGroup}\, 2$ is trivial. -/
theorem subsingleton_schurMultiplier_quaternionTwo :
    Subsingleton (Group.SchurMultiplier (QuaternionGroup 2)) :=
  subsingleton_schurMultiplier_quaternion (k := 1) le_rfl

/-- $|M(Q_8)| = 1$. -/
theorem natCard_schurMultiplier_quaternionTwo :
    Nat.card (Group.SchurMultiplier (QuaternionGroup 2)) = 1 :=
  natCard_schurMultiplier_quaternion (k := 1) le_rfl

/-- For every $k \ge 1$, $Z(Q_{2^k}) \le [Q_{2^k}, Q_{2^k}]$. -/
theorem center_le_commutator_quaternion_two_pow {k : ℕ} (hk : 1 ≤ k) :
    center (QuaternionGroup (2 ^ k)) ≤ commutator (QuaternionGroup (2 ^ k)) := by
  have hk2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  rw [QuaternionGroup.center_eq_zpowers_a hk2, QuaternionGroup.commutator_eq_zpowers_a_two,
    zpowers_le]; refine mem_zpowers_iff.mpr ⟨(2 ^ (k - 1) : ℕ), ?_⟩
  rw [zpow_natCast, show (a 2 : QuaternionGroup (2 ^ k)) = a 1 ^ 2 from
    (QuaternionGroup.a_one_pow 2).symm, ← pow_mul,
    show 2 * 2 ^ (k - 1) = 2 ^ k by rw [← pow_succ']; congr 1; omega, QuaternionGroup.a_one_pow]

/-- For every $k \ge 1$, the Schur multiplier of `DihedralGroup (2 ^ k)` is isomorphic to
$\mathbb{Z}/2\mathbb{Z}$, deduced directly from $M(Q_{2^k}) = 1$ via Lemma 1. -/
noncomputable def schurMultiplier_dihedral_addEquiv {k : ℕ} (hk : 1 ≤ k) :
    Group.SchurMultiplier (DihedralGroup (2 ^ k)) ≃+ ZMod 2 := by
  have hk2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  let G := QuaternionGroup (2 ^ k); let Z := center G
  have _ : Subsingleton (Group.SchurMultiplier G) := subsingleton_schurMultiplier_quaternion hk
  let R := LinearMap.range (Group.SchurMultiplier.map (QuotientGroup.mk' Z))
  have hR_bot : R = ⊥ := eq_bot_iff.mpr fun _ ⟨x, hx⟩ ↦ by
    rw [← hx, Subsingleton.elim x 0, map_zero]; exact Submodule.zero_mem ⊥
  have hinf : Z ⊓ commutator G = Z := inf_eq_left.mpr (center_le_commutator_quaternion_two_pow hk)
  let a2g : G := a ((2 ^ k : ℕ) : ZMod (2 * 2 ^ k))
  have hord : orderOf a2g = 2 := (QuaternionGroup.orderOf_eq_two_iff (by positivity)).mpr rfl
  let u : Additive ↥(Z ⊓ commutator G) := Additive.ofMul ⟨a2g, hinf.symm ▸ by
    change a2g ∈ center G; rw [QuaternionGroup.center_eq_zpowers_a hk2]; exact mem_zpowers a2g⟩
  have hu_two : (2 : ℤ) • u = 0 := by
    rw [two_zsmul]; exact Additive.toMul.injective <| Subtype.ext <| by
      have hsq := pow_orderOf_eq_one a2g; rwa [hord, sq] at hsq
  let φ : ZMod 2 →+ Additive ↥(Z ⊓ commutator G) :=
    ZMod.lift 2 ⟨zmultiplesHom _ u, by simpa using hu_two⟩
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    rcases (by decide : ∀ d : ZMod 2, d = 0 ∨ d = 1) (x - y) with h | h; · exact sub_eq_zero.mp h
    have h1 : a2g = 1 := congrArg Subtype.val <| ofMul_eq_zero.mp <|
      (by simpa using ZMod.lift_coe 2 ⟨zmultiplesHom _ u, by simpa using hu_two⟩ 1 :
        φ 1 = u).symm.trans (by rw [← h, map_sub, hxy, sub_self])
    rw [h1, orderOf_one] at hord; omega
  have _ : NeZero (2 ^ k) := ⟨by positivity⟩
  have _ : Finite (Additive ↥(Z ⊓ commutator G)) :=
    (Equiv.finite_iff Additive.toMul).mpr inferInstance
  exact (Group.SchurMultiplier.congr
    (QuaternionGroup.quotientCenterMulEquiv hk2)).symm.toAddEquiv.trans
    ((Submodule.quotEquivOfEqBot R hR_bot).symm.toAddEquiv.trans
      ((cokerSchurMultiplierQuotientAddEquiv Z (le_rfl : Z ≤ center G)).trans
        (AddEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, by
          rw [Nat.card_congr Additive.toMul, hinf, QuaternionGroup.natCard_center hk2,
            Nat.card_zmod]⟩)).symm))

/-- For every $k \ge 1$, $|M(D_{2^k})| = 2$. -/
theorem natCard_schurMultiplier_dihedral {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Group.SchurMultiplier (DihedralGroup (2 ^ k))) = 2 := by
  rw [Nat.card_congr (schurMultiplier_dihedral_addEquiv hk).toEquiv, Nat.card_zmod]

/-- $M(D_8) \simeq+ \mathbb{Z}/2\mathbb{Z}$ (`DihedralGroup 4`). -/
noncomputable def schurMultiplier_dihedralFour_addEquiv :
    Group.SchurMultiplier (DihedralGroup 4) ≃+ ZMod 2 :=
  schurMultiplier_dihedral_addEquiv (k := 2) (by decide)

/-- $|M(D_8)| = 2$ (`DihedralGroup 4`). -/
theorem natCard_schurMultiplier_dihedralFour :
    Nat.card (Group.SchurMultiplier (DihedralGroup 4)) = 2 :=
  natCard_schurMultiplier_dihedral (k := 2) (by decide)

end QuaternionAndDihedralSchurMultiplier

section SemidihedralSchurMultiplier

private abbrev sdA (k : ℕ) : SemidihedralGroup k := SplitMetacyclicGroup.a _ _ _ _
private abbrev sdS (k : ℕ) : SemidihedralGroup k := SplitMetacyclicGroup.s _ _ _ _

private lemma semidihedral_commutator_s_a {k : ℕ} :
    ⁅sdS k, sdA k⁆ = (sdA k) ^ (2 * 2 ^ (k + 1) - 2) := by
  have h2 : 2 ≤ 2 * 2 ^ (k + 1) := by have := Nat.one_le_pow (k + 1) 2 (by decide); omega
  dsimp only [sdS, sdA]; rw [SplitMetacyclicGroup.a_def,
    SplitMetacyclicGroup.commutatorElement_s_inl, SemidihedralGroup.val_scaleUnit, mul_one,
    ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  congr 2; rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
    ← pow_succ']; ring

/-- For every $k \in \mathbb{N}$, every stem central extension of `SemidihedralGroup k` has
trivial kernel. -/
theorem ker_eq_bot_of_isStemExtension_semidihedral {k : ℕ} {Γ : Type*} [Group Γ]
    {p : Γ →* SemidihedralGroup k} (hp : p.IsStemExtension) : p.ker = ⊥ := by
  have _ : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  let M := 2 ^ (k + 1); have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  obtain ⟨a', ha'⟩ := hp.surjective (sdA k); obtain ⟨s', hs'⟩ := hp.surjective (sdS k)
  obtain ⟨hz_ker, _, hconj_sa, _, hcomm_eq, hker_sq⟩ :=
    stem_splitMetacyclic_commutator hp semidihedral_commutator_s_a ha' hs'
  let c : Γ := ⁅s', a'⁆; let z : Γ := (a' ^ (2 * M - 2))⁻¹ * c; let w : Γ := a' ^ (4 * M)
  have hz_cen := hp.ker_le_center hz_ker; have hc_eq : c = a' ^ (2 * M - 2) * z := by
    dsimp only [z]; group
  have hz_pow : z ^ (2 * M) = 1 := by
    rw [pow_mul, hker_sq z ⟨hz_cen, hp.ker_le_commutator hz_ker⟩, one_pow]
  have hconj_s : s' * a' * s'⁻¹ = a' ^ (2 * M - 1) * z := by
    rw [hconj_sa]; change a' * c = _
    rw [hc_eq, ← mul_assoc, ← pow_succ', show 2 * M - 2 + 1 = 2 * M - 1 by omega]
  have hs2_cen : s' ^ 2 ∈ center Γ :=
    hp.ker_le_center (by rw [MonoidHom.mem_ker, map_pow, hs']; exact splitMetacyclic_s_sq _)
  have hw_pow : w ^ (M - 1) = 1 := by
    have hrel := mul_right_cancel <| ((by
      rw [show s' ^ 2 * a' * (s' ^ 2)⁻¹ = s' * (s' * a' * s'⁻¹) * s'⁻¹ by rw [sq]; group, hconj_s,
        show s' * (a' ^ (2 * M - 1) * z) * s'⁻¹ = (s' * a' ^ (2 * M - 1) * s'⁻¹) *
          (s' * z * s'⁻¹) by group, ← conj_pow, hconj_s, conj_eq_of_mem_center hz_cen s',
        (commute_of_mem_center hz_cen _).mul_pow, ← pow_mul, ← sq, mul_assoc, ← pow_succ,
        show 2 * M - 1 + 1 = 2 * M by omega,
        show (2 * M - 1) ^ 2 = (4 * M) * (M - 1) + 1 by zify [show 1 ≤ 2 * M by omega, hM1]; ring,
        pow_add, pow_mul, pow_one, mul_assoc,
        (commute_of_mem_center (pow_mem hz_cen (2 * M)) a').eq, mul_assoc] :
      s' ^ 2 * a' * (s' ^ 2)⁻¹ = (w ^ (M - 1) * z ^ (2 * M)) * a').symm.trans
      (conj_by_center_eq hs2_cen a')).trans (one_mul a').symm
    rwa [hz_pow, mul_one] at hrel
  refine ker_eq_bot_of_isStemExtension_of_natCard_commutator_le hp ?_
  rw [hcomm_eq, Nat.card_zpowers, SemidihedralGroup.natCard_commutator k,
    show 2 ^ (k + 2) = 2 * M by dsimp only [M]; rw [pow_succ']]
  exact Nat.le_of_dvd (by positivity) <| orderOf_dvd_of_pow_eq_one <| by
    change c ^ (2 * M) = 1
    rw [hc_eq, (commute_of_mem_center hz_cen _).mul_pow, hz_pow, mul_one, ← pow_mul,
      show (2 * M - 2) * (2 * M) = (4 * M) * (M - 1) by
        zify [show 2 ≤ 2 * M by omega, hM1]; ring,
      pow_mul, show a' ^ (4 * M) = w from rfl, hw_pow]

/-- For every $k \in \mathbb{N}$, the Schur multiplier of `SemidihedralGroup k` is trivial. -/
theorem subsingleton_schurMultiplier_semidihedral (k : ℕ) :
    Subsingleton (Group.SchurMultiplier (SemidihedralGroup k)) :=
  subsingleton_schurMultiplier_of_forall_stem_ker_eq_bot
    fun _ _ _ hp ↦ ker_eq_bot_of_isStemExtension_semidihedral hp

/-- For every $k \in \mathbb{N}$, $|M(\mathrm{SD}_k)| = 1$. -/
theorem natCard_schurMultiplier_semidihedral (k : ℕ) :
    Nat.card (Group.SchurMultiplier (SemidihedralGroup k)) = 1 :=
  have _ := subsingleton_schurMultiplier_semidihedral k; Nat.card_unique

end SemidihedralSchurMultiplier

/-! ## 4. Transfer Kernel Computations for Index-2 Subgroups -/

section TransferKernels

private lemma abelianization_of_injective_of_isMulCommutative {H : Type*} [Group H]
    [IsMulCommutative H]
      : Function.Injective (Group.Abelianization.of : H →* Group.Abelianization H)
      := by
  rw [← MonoidHom.ker_eq_bot_iff]; exact (Group.Abelianization.ker_of H).trans (commutator_eq_bot H)

private lemma commutator_le_of_index_eq_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) : commutator G ≤ H := by
  have _ := normal_of_index_eq_two hH; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : Nat.card (G ⧸ H) = 2 := by rw [← index_eq_card, hH]
  have _ : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  have _ := (isCyclic_of_prime_card hQ).isMulCommutative
  exact (QuotientGroup.ker_mk' H).symm ▸
    Group.Abelianization.commutator_le_ker (QuotientGroup.mk' H)

private lemma isMulCommutative_of_center_subgroup_index_eq_two {H : Type*} [Group H]
    {Z : Subgroup H} (hZc : Z ≤ center H) (hZi : Z.index = 2) : IsMulCommutative H := by
  obtain ⟨x, hx⟩ := index_eq_two_iff'.mp hZi; refine ⟨⟨fun a b ↦ ?_⟩⟩
  rcases (hx a).or.symm with ha | ha; · exact (mem_center_iff.mp (hZc ha) b).symm
  rcases (hx b).or.symm with hb | hb; · exact mem_center_iff.mp (hZc hb) a
  have ha' := hZc ha; have hb' := hZc hb
  rw [show a * b = x⁻¹ * ((x * a) * b) by group, ← mem_center_iff.mp ha' b,
    show x⁻¹ * (b * (x * a)) = x⁻¹ * (x⁻¹ * ((x * b) * (x * a))) by group,
    mem_center_iff.mp ha' (x * b),
    show x⁻¹ * (x⁻¹ * ((x * a) * (x * b))) = x⁻¹ * (a * (x * b)) by group,
    mem_center_iff.mp hb' a]; group

private lemma card_ker_of_range_eq_zpowers {G H : Type*} [Group G] [Group H] [Finite G]
    (φ : G →* H) {y : H} (hrange : φ.range = zpowers y)
    (hG : Nat.card G = 2 * orderOf y) : Nat.card ↥φ.ker = 2 := by
  have hmul := φ.ker.card_mul_index; rw [index_ker, hrange, Nat.card_zpowers, hG] at hmul
  obtain ⟨g, rfl⟩ : y ∈ φ.range := hrange ▸ mem_zpowers y
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_dvd_of_pos (orderOf_map_dvd φ g) (orderOf_pos g)) hmul

private lemma range_eq_zpowers_of_closure_pair {G A : Type*} [Group G] [Group A]
    (φ : Group.Abelianization G →* A) {u v : G} (hgen : closure ({u, v} : Set G) = ⊤)
    {y : A} (hu : φ (Group.Abelianization.of u) = y)
    (hv : φ (Group.Abelianization.of v) ∈ zpowers y) : φ.range = zpowers y := by
  refine le_antisymm ?_ (zpowers_le.mpr ⟨Group.Abelianization.of u, hu⟩)
  rintro _ ⟨q, rfl⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change φ (Group.Abelianization.of g) ∈ zpowers y
  induction (hgen ▸ mem_top g : g ∈ closure ({u, v} : Set G)) using closure_induction with
  | mem _ hx => rcases hx with rfl | rfl; exacts [hu ▸ mem_zpowers y, hv]
  | one => rw [map_one, map_one]; exact one_mem _
  | mul _ _ _ _ ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
  | inv _ _ ha => rw [map_inv, map_inv]; exact inv_mem ha

private lemma verHom_of_sq_eq_one {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]
    (hH : H.index = 2) {g : G} (hg : g ∉ H) (hsq : g ^ 2 = 1) :
    verHom H (Group.Abelianization.of g) = 1 := by
  rw [verHom_of_notMem_of_index_eq_two hH hg,
    (fun _ ↦ Subtype.ext hsq : ∀ hp, (⟨g ^ 2, hp⟩ : H) = 1) _, map_one]

/-- **Klein four-group transfer kernel**: for every index-$2$ subgroup $H$ of $C_2 \times C_2$,
$|\ker(\mathrm{Ver}_H)| = 4$ (matching row 1 of the Furtwängler--Kisilevsky table). -/
theorem natCard_ker_verHom_kleinFour
    (H : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker = 4 := by
  have h2 : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
  have htriv : verHom H = 1 := Group.Abelianization.hom_ext _ _ <| MonoidHom.ext fun g ↦ by
    change verHom H (Group.Abelianization.of g) = 1
    rw [verHom_of_of_isMulCommutative hH,
      show (⟨g ^ 2, _⟩ : H) = 1 from Subtype.ext (Prod.ext (h2 g.1) (h2 g.2)), map_one]
  rw [htriv, MonoidHom.ker_one, card_top, ← Nat.card_congr (Group.Abelianization.equivOfComm
    (H := Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).toEquiv, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma quaternionTwo_sq_eq_a_two {g : QuaternionGroup 2}
    (hg1 : g ≠ 1) (hg2 : g ≠ QuaternionGroup.a 2) : g ^ 2 = QuaternionGroup.a 2 := by
  rcases g with i | i <;> revert i hg1 hg2 <;> decide

private lemma quaternionTwo_orderOf_eq_four {g : QuaternionGroup 2}
    (hg1 : g ≠ 1) (hg2 : g ≠ QuaternionGroup.a 2) : orderOf g = 4 := by
  have hsq := quaternionTwo_sq_eq_a_two hg1 hg2
  obtain ⟨r, hr, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one
    (by rw [show 2 ^ 2 = 2 * 2 by rfl, pow_mul, hsq]; decide : g ^ (2 ^ 2) = 1))
  have hr2 : r = 2 := by_contra fun hne ↦ absurd (hsq ▸ orderOf_dvd_iff_pow_eq_one.mp
    (hord ▸ Nat.pow_dvd_pow 2 (by omega : r ≤ 1))) (by decide)
  rw [hord, hr2]; rfl

private lemma quaternionTwo_mul_conj_eq_one {h t : QuaternionGroup 2}
    (h1 : t ≠ 1) (h2 : t ≠ QuaternionGroup.a 2) (h3 : t ≠ h) (h4 : t ≠ h⁻¹) :
    h * (t⁻¹ * h * t) = 1 := by
  rcases h with i | i <;> rcases t with j | j <;> revert i j h1 h2 h3 h4 <;> decide

/-- **Quaternion $Q_8$ transfer kernel**: for every index-$2$ subgroup $H$ of `QuaternionGroup 2`,
$|\ker(\mathrm{Ver}_H)| = 2$ (matching row 2 of the Furtwängler--Kisilevsky table). -/
theorem natCard_ker_verHom_quaternionTwo (H : Subgroup (QuaternionGroup 2)) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker = 2 := by
  have hcardH : Nat.card H = 4 := by
    have hmul := H.card_mul_index; rw [hH, QuaternionGroup.nat_card] at hmul; omega
  have ha2_mem : (QuaternionGroup.a 2 : QuaternionGroup 2) ∈ H :=
    (QuaternionGroup.commutator_eq_zpowers_a_two 2 ▸ commutator_le_of_index_eq_two hH :
      zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) ≤ H) (mem_zpowers _)
  have ha2_ord : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
    (QuaternionGroup.orderOf_eq_two_iff (n := 2) (by decide)).mpr rfl
  obtain ⟨x, hxH, hx1, hx2⟩ : ∃ x ∈ H, x ≠ 1 ∧ x ≠ QuaternionGroup.a 2 := by
    by_contra h; push Not at h
    have hle : H ≤ zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) := fun y hy ↦
      if hy1 : y = 1 then hy1 ▸ one_mem _ else by rw [h y hy hy1]; exact mem_zpowers _
    have hc := card_le_of_le hle; rw [Nat.card_zpowers, ha2_ord, hcardH] at hc; omega
  have _ : IsMulCommutative H := (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨⟨x, hxH⟩,
    eq_top_of_card_eq _ (by rw [Nat.card_zpowers, orderOf_mk,
      quaternionTwo_orderOf_eq_four hx1 hx2, hcardH])⟩).isMulCommutative
  obtain ⟨t, ht⟩ := exists_notMem_of_index_eq_two hH
  let y : Group.Abelianization H := Group.Abelianization.of ⟨QuaternionGroup.a 2, ha2_mem⟩
  have hnot {g : QuaternionGroup 2} (hg : g ∉ H) : verHom H (Group.Abelianization.of g) = y := by
    rw [verHom_of_notMem_of_index_eq_two hH hg]; exact congrArg Group.Abelianization.of (Subtype.ext
      (quaternionTwo_sq_eq_a_two (fun e ↦ hg (e ▸ H.one_mem)) (fun e ↦ hg (e ▸ ha2_mem))))
  have hrange : (verHom H).range = zpowers y := le_antisymm
    (by rintro _ ⟨q, rfl⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        change verHom H (Group.Abelianization.of g) ∈ zpowers y; by_cases hg : g ∈ H
        · rw [verHom_of_mem_of_index_eq_two hH ht hg, show (⟨g, hg⟩ * ⟨t⁻¹ * g * t, _⟩ : H) = 1
            from Subtype.ext (quaternionTwo_mul_conj_eq_one (fun e ↦ ht (e ▸ H.one_mem))
              (fun e ↦ ht (e ▸ ha2_mem)) (fun e ↦ ht (e ▸ hg)) (fun e ↦ ht (e ▸ H.inv_mem hg))),
            map_one]; exact one_mem _
        · exact (hnot hg).symm ▸ mem_zpowers y) (zpowers_le.mpr ⟨Group.Abelianization.of t,
          hnot ht⟩)
  have _ : Finite (Group.Abelianization (QuaternionGroup 2)) := Quotient.finite _
  have _ := QuaternionGroup.isKleinFour_abelianization_of_even ⟨1, rfl⟩
  refine card_ker_of_range_eq_zpowers (verHom H) hrange ?_
  rw [IsKleinFour.card_four, orderOf_injective _
    (abelianization_of_injective_of_isMulCommutative (H := H)), orderOf_mk, ha2_ord]

private lemma modular_a_orderOf (k : ℕ) : orderOf (modA k) = 2 ^ (k + 2) := by
  dsimp only [modA]; rw [SplitMetacyclicGroup.a_def,
    orderOf_injective _ SemidirectProduct.inl_injective]; exact ZMod.addOrderOf_one (2 ^ (k + 2))

private lemma modular_isMulCommutative_of_index_eq_two {k : ℕ}
    (H : Subgroup (ModularMaximalCyclicGroup 2 k)) (hH : H.index = 2) : IsMulCommutative H := by
  have _ := normal_of_index_eq_two hH
  have hcen_le : center (ModularMaximalCyclicGroup 2 k) ≤ H := by
    rw [ModularMaximalCyclicGroup.center_eq_zpowers Nat.prime_two k, zpowers_le,
      ← show modA k ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd
        ((2 : ℕ) : ZMod (2 ^ (k + 2)))) by dsimp only [modA]; rw [SplitMetacyclicGroup.a_def,
          ← SemidirectProduct.inl.map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]]
    have h := H.pow_index_mem (modA k); rwa [hH] at h
  let Z : Subgroup H := (center (ModularMaximalCyclicGroup 2 k)).subgroupOf H
  have hcardH : Nat.card H = 2 ^ (k + 2) := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    (by have h := H.card_mul_index; rwa [hH, ModularMaximalCyclicGroup.nat_card 2 k,
      show (2 : ℕ) ^ (k + 3) = 2 ^ (k + 2) * 2 from pow_succ 2 (k + 2)] at h)
  have hZi : Z.index = 2 := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (k + 1)) <| by
    have hmul := Z.card_mul_index; rw [Nat.card_congr (subgroupOfEquivOfLe hcen_le).toEquiv,
      ModularMaximalCyclicGroup.natCard_center Nat.prime_two k, hcardH] at hmul
    exact hmul.trans (pow_succ 2 (k + 1))
  exact isMulCommutative_of_center_subgroup_index_eq_two (fun _ hx ↦ mem_center_iff.mpr fun y ↦
    Subtype.ext (mem_center_iff.mp (mem_subgroupOf.mp hx) y.1)) hZi

private lemma modular_s_inv (k : ℕ) : (modS k)⁻¹ = modS k :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact splitMetacyclic_s_sq _)

private lemma modular_s_conj_a (k : ℕ) :
    (modS k)⁻¹ * modA k * modS k = modA k * modA k ^ (2 ^ (k + 1)) := by
  rw [modular_s_inv]; nth_rw 2 [← modular_s_inv k]
  rw [show modS k * modA k * (modS k)⁻¹ = ⁅modS k, modA k⁆ * modA k by
    rw [commutatorElement_def]; group, modular_commutator_s_a, (Commute.pow_self (modA k) _).eq]

private lemma modular_a_conj_s (k : ℕ) :
    (modA k)⁻¹ * modS k * modA k = modS k * modA k ^ (2 ^ (k + 1)) := by
  have hz : modA k ^ (2 ^ (k + 1)) ∈ center (ModularMaximalCyclicGroup 2 k) := by
    rw [ModularMaximalCyclicGroup.center_eq_zpowers Nat.prime_two k]
    refine mem_zpowers_iff.mpr ⟨(2 ^ k : ℕ), ?_⟩
    dsimp only [modA]; rw [zpow_natCast, SplitMetacyclicGroup.a_def,
      ← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inl.map_pow, ← ofAdd_nsmul,
      ← ofAdd_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one]; congr 2; push_cast; rw [← pow_succ]
  have h := congrArg (fun x ↦ (modA k)⁻¹ * x * modS k) (modular_s_conj_a k)
  rw [modular_s_inv, inv_mul_cancel_left, (commute_of_mem_center hz (modS k)).symm.eq] at h
  rw [show (modA k)⁻¹ * modS k * modA k = (modA k)⁻¹ * (modS k * modA k * modS k) * modS k by
    rw [mul_assoc _ _ (modS k), mul_assoc _ (modS k) (modS k), ← sq, splitMetacyclic_s_sq _,
      mul_one, mul_assoc], h]

/-- **Modular $2$-group transfer kernel**: for every $k \ge 1$ and every index-$2$ subgroup
$H \le \mathrm{Mod}_{2, k}$, $|\ker(\mathrm{Ver}_H)| = 2$. -/
theorem natCard_ker_verHom_modular {k : ℕ} (hk : 1 ≤ k)
    (H : Subgroup (ModularMaximalCyclicGroup 2 k)) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker = 2 := by
  have _ := normal_of_index_eq_two hH; have _ := modular_isMulCommutative_of_index_eq_two H hH
  have ha2_mem : modA k ^ 2 ∈ H := by have h := H.pow_index_mem (modA k); rwa [hH] at h
  have hgen : closure ({modA k, modS k} : Set (ModularMaximalCyclicGroup 2 k)) = ⊤ :=
    closure_a_s_eq_top_splitMetacyclic_two (ModularMaximalCyclicGroup.scaleUnit_pow 2 k)
  have hof_inj := abelianization_of_injective_of_isMulCommutative (H := H)
  obtain ⟨y, hrange, hy_ord⟩ : ∃ y : Group.Abelianization H,
      (verHom H).range = zpowers y ∧ orderOf y = 2 ^ (k + 1) := by
    by_cases haH : modA k ∈ H
    · have hsH : modS k ∉ H := fun hsH ↦ by
        have htop : H = ⊤ := eq_top_iff.mpr
          (hgen ▸ (closure_le H).mpr (by rintro _ (rfl | rfl) <;> assumption))
        rw [htop, index_top] at hH; omega
      let y := Group.Abelianization.of (⟨modA k * ((modS k)⁻¹ * modA k * modS k),
        H.mul_mem haH ((normal_of_index_eq_two hH).conj_mem' (modA k) haH (modS k))⟩ : H)
      refine ⟨y, range_eq_zpowers_of_closure_pair (verHom H) hgen
        (verHom_of_mem_of_index_eq_two hH hsH haH)
        (by rw [verHom_of_sq_eq_one hH hsH (splitMetacyclic_s_sq _)]; exact one_mem _), ?_⟩
      dsimp only [y]; rw [orderOf_injective _ hof_inj, orderOf_mk, show modA k *
        ((modS k)⁻¹ * modA k * modS k) = modA k ^ (2 + 2 ^ (k + 1)) by
          rw [modular_s_conj_a, ← mul_assoc (modA k), ← sq, ← pow_add], orderOf_pow,
        modular_a_orderOf, gcd_two_pow_add_two hk, pow_succ' 2 (k + 1),
        Nat.mul_div_right _ (by decide)]
    · let y := Group.Abelianization.of (⟨modA k ^ 2, ha2_mem⟩ : H)
      refine ⟨y, range_eq_zpowers_of_closure_pair (verHom H) hgen
        (verHom_of_notMem_of_index_eq_two hH haH) ?_, ?_⟩
      · by_cases hsH : modS k ∈ H
        · rw [verHom_of_mem_of_index_eq_two hH haH hsH, show (⟨modS k, hsH⟩ *
            ⟨(modA k)⁻¹ * modS k * modA k, (normal_of_index_eq_two hH).conj_mem' (modS k) hsH
              (modA k)⟩ : H) = ⟨modA k ^ 2, ha2_mem⟩ ^ (2 ^ k) from Subtype.ext (by
            change modS k * ((modA k)⁻¹ * modS k * modA k) = (modA k ^ 2) ^ (2 ^ k)
            rw [modular_a_conj_s, ← mul_assoc (modS k), ← sq, splitMetacyclic_s_sq _, one_mul,
              ← pow_mul, ← pow_succ' 2 k]), map_pow]; exact pow_mem (mem_zpowers y) _
        · rw [verHom_of_sq_eq_one hH hsH (splitMetacyclic_s_sq _)]; exact one_mem _
      · dsimp only [y]; rw [orderOf_injective _ hof_inj, orderOf_mk, orderOf_pow, modular_a_orderOf,
          Nat.gcd_eq_right (dvd_pow_self 2 (by omega)), pow_succ' 2 (k + 1),
          Nat.mul_div_right _ (by decide)]
  have _ : Finite (Group.Abelianization (ModularMaximalCyclicGroup 2 k)) := Quotient.finite _
  exact card_ker_of_range_eq_zpowers (verHom H) hrange <| by
    rw [Nat.card_congr (ModularMaximalCyclicGroup.abelianizationMulEquiv 2 k).toEquiv,
      Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, hy_ord, mul_comm]

/-- **Modular $2$-group $M_{2^n}$ transfer kernel**: for every $n \ge 4$ and every index-$2$
subgroup $H \le M_{2^n} = \mathrm{Mod}_{2, n-3}$, $|\ker(\mathrm{Ver}_H)| = 2$. -/
theorem natCard_ker_verHom_modular_two_pow {n : ℕ} (hn : 4 ≤ n)
    (H : Subgroup (ModularMaximalCyclicGroup 2 (n - 3))) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker = 2 :=
  natCard_ker_verHom_modular (by omega) H hH

end TransferKernels

end Papers.arxiv_2610_38640
