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

import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.Sylow

/-!
# Exceptional Case (v) for `arXiv:2610.27846`

Formalizes Equation `\label{A4}` and Lemma 7 (Section 5, case (v)) of Pálfy--Simonyi,
"Finite groups with large sum of element orders compared to cyclic groups" (`arXiv:2610.27846`):
$\{2, 3\}$-groups whose minimum cyclic-subgroup index is $4$ and whose Sylow $3$-subgroup is
not normal.

## Main declarations

* `Papers.arxiv_2610_27846.lemma7_eq_a4_bound`: Eq. `\label{A4}` upper bound on $\psi'(G)$.
* `Papers.arxiv_2610_27846.lemma7_index_four_two_three`: Lemma 7, showing
  $\psi'(G) \ge 1/3$ forces $|G| = 4 \cdot 3^b$, $G \simeq^* (C_2 \times C_2) \rtimes C_{3^b}$,
  and $\psi'(G) = \frac{13}{33} + \frac{2}{33 \psi(3^b)}$.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 555--567 (Eq. `\label{A4}`): `lemma7_eq_a4_bound`.
* Lines 546--578: `lemma7_index_four_two_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27846

section A4Helpers

private abbrev V4 : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

private def v4MulEquiv : Multiplicative (ZMod 2 × ZMod 2) ≃* V4 :=
  ⟨⟨fun x ↦ (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2),
    fun y ↦ .ofAdd (y.1.toAdd, y.2.toAdd), fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma card_subOf {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv

private lemma card_mapHom {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (K : Subgroup G) : Nat.card (K.map f) = Nat.card K :=
  Nat.card_congr (Subgroup.equivMapOfInjective K f hf).symm.toEquiv

private lemma eq_of_le_idx {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A ≤ B) (hidx : A.index = B.index) : B = A :=
  (Subgroup.eq_of_le_of_card_ge hAB (Nat.mul_right_cancel (B.index_eq_card ▸ Nat.card_pos)
    (B.card_mul_index.trans (hidx ▸ A.card_mul_index).symm)).le).symm

private lemma conj_sylow3_eq {G : Type*} [Group G] [Finite G] {b : ℕ}
    {C Q : Subgroup G} [IsCyclic C] (hQC : Q ≤ C) (hQcard : Nat.card Q = 3 ^ b)
    {g : G} (hC : C.map (MulAut.conj g).toMonoidHom ≤ C) :
    Q.map (MulAut.conj g).toMonoidHom = Q := by
  let Q' := Q.map (MulAut.conj g).toMonoidHom
  have hQ'C : Q' ≤ C := fun _ ⟨x, hx, h⟩ ↦ h ▸ hC (Subgroup.mem_map_of_mem _ (hQC hx))
  have hm := congrArg (Subgroup.map C.subtype) (by
    rw [IsCyclic.subgroup_eq_iff_card_eq, card_subOf hQ'C, card_subOf hQC,
      card_mapHom _ (MulAut.conj g).injective Q, hQcard] : Q'.subgroupOf C = Q.subgroupOf C)
  rwa [Subgroup.map_subgroupOf_eq_of_le hQ'C, Subgroup.map_subgroupOf_eq_of_le hQC] at hm

private lemma eos_ite {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [DecidablePred (· ∈ K)] :
    Monoid.elementOrderSum K = ∑ g : G, if g ∈ K then orderOf g else 0 := by
  let _ := Fintype.ofFinite K; rw [Monoid.elementOrderSum_eq_sum, ← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ ↦ (x : G))
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ (Subgroup.orderOf_coe x).symm)

private lemma syl_card {G : Type*} [Group G] [Finite G] {p q a b : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hpq : p ≠ q) (hcard : Nat.card G = p ^ a * q ^ b) (P : Sylow p G) :
    Nat.card (P : Subgroup G) = p ^ a := by
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ q ^ b :=
    fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  rw [P.card_eq_multiplicity, hcard, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero), Finsupp.add_apply, hp.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd hnd]; simp

private lemma syl_ofCard {G : Type*} [Group G] [Finite G] {p q a b : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hpq : p ≠ q) (hcard : Nat.card G = p ^ a * q ^ b)
    {H : Subgroup G} (hH : Nat.card H = p ^ a) : ∃ P : Sylow p G, (P : Subgroup G) = H :=
  ⟨Sylow.ofCard H (by rw [hH, ← syl_card hq hpq hcard (default : Sylow p G),
    Sylow.card_eq_multiplicity]), Sylow.coe_ofCard _ _⟩

private def conjAutIso {G H : Type*} [Group G] [Group H] (K : Subgroup G) (hK : K.Normal)
    (e : K ≃* H) : G →* MulAut H where
  toFun g := (e.symm.trans ⟨⟨fun v ↦ ⟨g * v.1 * g⁻¹, hK.conj_mem v.1 v.2 g⟩,
    fun v ↦ ⟨g⁻¹ * v.1 * g, by simpa using hK.conj_mem v.1 v.2 g⁻¹⟩,
    fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩,
    fun _ _ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group)⟩).trans e
  map_one' := MulEquiv.ext fun x ↦ by
    change e ⟨1 * (e.symm x).1 * 1⁻¹, _⟩ = x; simp
  map_mul' a b := MulEquiv.ext fun x ↦ congrArg e <| Subtype.ext <| by
    change (a * b) * (e.symm x).1 * (a * b)⁻¹ =
      a * (e.symm (e ⟨b * (e.symm x).1 * b⁻¹, _⟩)).1 * a⁻¹
    rw [e.symm_apply_apply]; dsimp; group

private lemma conjAutIso_apply {G H : Type*} [Group G] [Group H] (K : Subgroup G) (hK : K.Normal)
    (e : K ≃* H) (g : G) (v : K) : (e.symm (conjAutIso K hK e g (e v)) : G) = g * v.1 * g⁻¹ := by
  change (e.symm (e ⟨g * (e.symm (e v)).1 * g⁻¹, hK.conj_mem _ (e.symm (e v)).2 g⟩) : G) = _
  rw [e.symm_apply_apply]; change g * (e.symm (e v)).1 * g⁻¹ = g * v.1 * g⁻¹
  rw [e.symm_apply_apply]

private lemma fin4_compl {x y a b c : Fin 4} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (hx1 : x ≠ a)
    (hx2 : x ≠ b) (hx3 : x ≠ c) (hy1 : y ≠ a) (hy2 : y ≠ b) (hy3 : y ≠ c) : x = y := by
  rw [Fin.ext_iff]; simp only [ne_eq, Fin.ext_iff] at *; omega

private lemma multiset_sum_le_four {m : Multiset ℕ} (hsum : m.sum ≤ 4) (hge : ∀ a ∈ m, 2 ≤ a) :
    m = 0 ∨ m = {2} ∨ m = {3} ∨ m = {4} ∨ m = {2, 2} := by
  induction m using Quotient.inductionOn with
  | h l => match l with
    | [] => exact Or.inl rfl
    | [a] => have := hge a (by simp); have : a ≤ 4 := by simpa using hsum
             rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl <;>
               [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl));
                exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
    | [a, b] => have := hge a (by simp); have := hge b (by simp)
                have : a + b ≤ 4 := by simpa using hsum
                obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 2 := by omega
                exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | a :: b :: c :: _ =>
      have := hge a (by simp); have := hge b (by simp); have := hge c (by simp)
      have : a + (b + c) ≤ 4 := le_trans (by simp) hsum; omega

private lemma perm_fin4_cycleType (σ : Equiv.Perm (Fin 4)) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {3} ∨
      σ.cycleType = {4} ∨ σ.cycleType = {2, 2} :=
  multiset_sum_le_four (by simpa using σ.sum_cycleType_le)
    fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha

private def a4Stab (i : Fin 4) : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {σ | (σ : Equiv.Perm (Fin 4)) i = i}; one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.1 (b.1 i) = i; rw [hb, ha]
  inv_mem' {σ} ha := by
    change σ.1.symm i = i; conv_lhs => rw [← ha]; exact σ.1.symm_apply_apply i

private def a4InvPerm : Fin 3 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 1 * Equiv.swap 2 3 | 1 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 2 => Equiv.swap 0 3 * Equiv.swap 1 2

private def a4Inv (j : Fin 3) : alternatingGroup (Fin 4) :=
  ⟨a4InvPerm j, Equiv.Perm.mem_alternatingGroup.mpr (by
    have hs : ∀ a b c d : Fin 4, a ≠ b → c ≠ d →
        Equiv.Perm.sign (Equiv.swap a b * Equiv.swap c d) = 1 := fun a b c d hab hcd ↦ by
      rw [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide
    fin_cases j <;> exact hs _ _ _ _ (by decide) (by decide))⟩

private lemma a4Inv_sq (j : Fin 3) : a4Inv j ^ 2 = 1 :=
  Subtype.ext (Equiv.ext fun i ↦ by fin_cases j <;> fin_cases i <;> decide)

private lemma a4Inv_ne_one (j : Fin 3) : a4Inv j ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun x : alternatingGroup (Fin 4) ↦ x.1 0) h
  fin_cases j <;> exact absurd h0 (by decide)

private lemma mem_zpowers_a4Inv_iff (j : Fin 3) (σ : alternatingGroup (Fin 4)) :
    σ ∈ Subgroup.zpowers (a4Inv j) ↔ σ = 1 ∨ σ = a4Inv j := by
  rw [Subgroup.mem_zpowers_iff]; refine ⟨?_, fun h ↦ h.elim (⟨0, · ▸ rfl⟩) (⟨1, · ▸ by simp⟩)⟩
  rintro ⟨k, rfl⟩; have h2 : a4Inv j ^ (2 : ℤ) = 1 := by exact_mod_cast a4Inv_sq j
  rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    [left; right] <;> simp [← two_mul, zpow_add, zpow_mul, h2]

private lemma a4_cover_trichotomy (σ : alternatingGroup (Fin 4)) (hσ : σ ≠ 1) :
    ((∃! i : Fin 4, (σ : Equiv.Perm (Fin 4)) i = i) ∧ ∀ j : Fin 3, σ ≠ a4Inv j) ∨
      ((∀ i : Fin 4, (σ : Equiv.Perm (Fin 4)) i ≠ i) ∧ ∃! j : Fin 3, σ = a4Inv j) := by
  let τ := (σ : Equiv.Perm (Fin 4))
  have hsign : Equiv.Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.mp σ.2
  rcases perm_fin4_cycleType τ with hct | hct | hct | hct | hct
  · exact absurd (Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp hct)) hσ
  · rw [Equiv.Perm.sign_of_cycleType, hct] at hsign; exact absurd hsign (by decide)
  · have hsupp : τ.support.card = 3 := by rw [← τ.sum_cycleType, hct]; decide
    have hc : (Finset.univ.filter fun i : Fin 4 ↦ τ i = i).card = 1 := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : Fin 4 ↦ τ i = i)
      have hflt : (Finset.univ.filter fun i : Fin 4 ↦ ¬ τ i = i) = τ.support := by ext; simp
      rw [hflt, hsupp, Finset.card_fin] at hadd; omega
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hc
    have hi : τ i = i := (Finset.mem_filter.mp
      (hi_eq ▸ Finset.mem_singleton_self i : i ∈ Finset.univ.filter fun k ↦ τ k = k)).2
    have hord3 : orderOf σ = 3 := by rw [← Subgroup.orderOf_coe, ← τ.lcm_cycleType, hct]; decide
    exact Or.inl ⟨⟨i, hi, fun i' h' ↦ Finset.mem_singleton.mp
      (hi_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)⟩, fun j hj ↦ by
      have : 3 ∣ 2 := hord3 ▸ orderOf_dvd_of_pow_eq_one (hj ▸ a4Inv_sq j); omega⟩
  · rw [Equiv.Perm.sign_of_cycleType, hct] at hsign; exact absurd hsign (by decide)
  · have hsupp : τ.support = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [← τ.sum_cycleType, hct]; decide)
    have hfix : ∀ i : Fin 4, τ i ≠ i :=
      fun i ↦ Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ i)
    have hsq : ∀ i : Fin 4, τ (τ i) = i := fun i ↦ DFunLike.congr_fun
      (pow_orderOf_eq_one τ ▸ (by rw [← τ.lcm_cycleType, hct]; decide : orderOf τ = 2) ▸
        rfl : τ ^ 2 = 1) i
    have hτ : ∀ j : Fin 3, τ 0 = a4InvPerm j 0 → σ = a4Inv j := fun j h0 ↦ by
      have hf_sq : ∀ k : Fin 3, ∀ i : Fin 4, a4InvPerm k (a4InvPerm k i) = i := by decide
      have hf_fix : ∀ k : Fin 3, ∀ i : Fin 4, a4InvPerm k i ≠ i := by decide
      refine Subtype.ext (Equiv.ext fun i ↦ ?_)
      rcases eq_or_ne i 0 with rfl | hi0; · exact h0
      rcases eq_or_ne i (a4InvPerm j 0) with rfl | hia
      · exact (h0 ▸ hsq 0).trans (hf_sq j 0).symm
      · exact fin4_compl (hf_fix j 0).symm hi0.symm hia.symm
          (fun h ↦ hia (τ.injective (h.trans (h0 ▸ hsq 0).symm)))
          (fun h ↦ hi0 (τ.injective (h.trans h0.symm))) (hfix i)
          (fun h ↦ hia ((a4InvPerm j).injective (h.trans (hf_sq j 0).symm)))
          (fun h ↦ hi0 ((a4InvPerm j).injective h)) (hf_fix j i)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, σ = a4Inv j := by
      rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (τ 0) with
        h | h | h | h <;> [exact absurd h (hfix 0); exact ⟨0, hτ 0 h⟩;
        exact ⟨1, hτ 1 h⟩; exact ⟨2, hτ 2 h⟩]
    refine Or.inr ⟨hfix, ⟨j, hj, fun m hm ↦ ?_⟩⟩
    have h0 := congrArg (fun x : alternatingGroup (Fin 4) ↦ x.1 0) (hm.symm.trans hj)
    fin_cases m <;> fin_cases j <;> first | rfl | exact absurd h0 (by decide)

private lemma a4_stab0_cube_eq_one (σ : alternatingGroup (Fin 4))
    (h0 : (σ : Equiv.Perm (Fin 4)) 0 = 0) : σ ^ 3 = 1 := by
  let τ := (σ : Equiv.Perm (Fin 4))
  have hle : τ.support.card ≤ (Finset.univ.erase (0 : Fin 4)).card := Finset.card_le_card
    fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hx0 ↦ (Equiv.Perm.mem_support.mp hx) (by subst hx0; exact h0), Finset.mem_univ _⟩
  have hsum : τ.cycleType.sum ≤ 3 := τ.sum_cycleType.symm ▸ (by simpa using hle)
  have hsign : Equiv.Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.mp σ.2
  rcases perm_fin4_cycleType τ with h | h | h | h | h
  · rw [show σ = 1 from Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h), one_pow]
  · rw [Equiv.Perm.sign_of_cycleType, h] at hsign; exact absurd hsign (by decide)
  · rw [← show orderOf σ = 3 by rw [← Subgroup.orderOf_coe, ← τ.lcm_cycleType, h]; decide,
      pow_orderOf_eq_one]
  · rw [Equiv.Perm.sign_of_cycleType, h] at hsign; exact absurd hsign (by decide)
  · rw [h] at hsum; norm_num at hsum

private lemma a4_ker_le_center {G : Type*} [Group G] [Finite G] {b : ℕ} {C : Subgroup G}
    (hCcyc : IsCyclic C) (hCidx : C.index = 4) {Q : Sylow 3 G} (hQC : (Q : Subgroup G) ≤ C)
    (hQcard : Nat.card (Q : Subgroup G) = 3 ^ b) (hQ_notNorm : ¬ (Q : Subgroup G).Normal)
    (hnorm_eq : Subgroup.normalizer (Q : Set G) = C) (eS : Sylow 3 G ≃ Fin 4) :
    ((eS.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 3 G))).ker ≤
      Subgroup.center G := by
  set φ := (eS.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 3 G))
  have hker_fix : ∀ x ∈ φ.ker, ∀ S : Sylow 3 G, x • S = S := fun x hx S ↦ by
    simpa [φ] using congrArg (fun σ : Equiv.Perm (Fin 4) ↦ eS.symm (σ (eS S)))
      (MonoidHom.mem_ker.mp hx)
  let H := Subgroup.centralizer (φ.ker : Set G)
  have hconj_le : ∀ g : G, C.map (MulAut.conj g).toMonoidHom ≤ H := fun g _ ⟨c, hc, hcg⟩ ↦
    Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
      have hmemC : g⁻¹ * n * g ∈ C := hnorm_eq ▸ Sylow.smul_eq_iff_mem_normalizer.mp (by
        rw [mul_smul, mul_smul, hker_fix n hn (g • Q), inv_smul_smul])
      have hc' : c * (g⁻¹ * n * g) = (g⁻¹ * n * g) * c :=
        let _ := hCcyc.commGroup; congrArg Subtype.val (mul_comm (⟨c, hc⟩ : C) ⟨_, hmemC⟩)
      have heq : n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
      rw [← hcg, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, heq, ← hc']; group
  have hCH : C ≤ H := fun c hc ↦ hconj_le 1 ⟨c, hc, by simp⟩
  have hdvd4 : H.index ∣ 4 := hCidx ▸ Subgroup.index_dvd_of_le hCH
  have hne2 : H.index ≠ 2 := fun h2 ↦ by
    have hidx2 : (C.subgroupOf H).index = 2 := by
      have hrel := Subgroup.relIndex_mul_index hCH; rw [Subgroup.relIndex, h2, hCidx] at hrel; omega
    have hC_norm := Subgroup.normal_of_index_eq_two hidx2
    have hce : ∀ u ∈ H, (Q : Subgroup G).map (MulAut.conj u).toMonoidHom = (Q : Subgroup G) :=
      fun u hu ↦ conj_sylow3_eq hQC hQcard
        (fun _ ⟨c, hc, hcu⟩ ↦ hcu ▸ hC_norm.conj_mem ⟨c, hCH hc⟩ hc ⟨u, hu⟩)
    have hH_norm_Q : H ≤ Subgroup.normalizer (Q : Set G) := fun h hh ↦
      Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨fun hx ↦ hce h hh ▸ Subgroup.mem_map_of_mem _ hx,
        fun hx ↦ by
          have hm : (MulAut.conj h⁻¹).toMonoidHom (h * x * h⁻¹) ∈
              (Q : Subgroup G).map (MulAut.conj h⁻¹).toMonoidHom := Subgroup.mem_map_of_mem _ hx
          rw [hce h⁻¹ (H.inv_mem hh)] at hm; simpa [MulAut.conj_apply, mul_assoc] using hm⟩
    have heq := le_antisymm (hnorm_eq ▸ hH_norm_Q) hCH; rw [heq, hCidx] at h2; omega
  have hne4 : H.index ≠ 4 := fun h4 ↦ hQ_notNorm ⟨fun q hq g ↦
    (conj_sylow3_eq hQC hQcard (eq_of_le_idx hCH (hCidx.trans h4.symm) ▸ hconj_le g)) ▸
      Subgroup.mem_map_of_mem _ hq⟩
  have hH_top : H = ⊤ := Subgroup.index_eq_one.mp <| by
    have := Nat.pos_of_dvd_of_pos hdvd4 (by decide); have := Nat.le_of_dvd (by decide) hdvd4
    have hne3 : H.index ≠ 3 := fun h3 ↦ absurd (h3 ▸ hdvd4) (by decide); omega
  exact fun n hn ↦ Subgroup.mem_center_iff.mpr fun g ↦
    ((hH_top ▸ Subgroup.mem_top g : g ∈ H) n hn).symm

private lemma a4_range_eq_alternating {G : Type*} [Group G] {b : ℕ} {C : Subgroup G}
    (hCcyc : IsCyclic C) (hCidx : C.index = 4) {Q : Sylow 3 G}
    (hQcard : Nat.card (Q : Subgroup G) = 3 ^ b) (hQ_notNorm : ¬ (Q : Subgroup G).Normal)
    (φ : G →* Equiv.Perm (Fin 4)) (hNC : φ.ker ≤ C) (hNZ : φ.ker ≤ Subgroup.center G) :
    φ.range = alternatingGroup (Fin 4) := by
  have hperm24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_eq_fintype_card]; decide
  have hdvd4 : 4 ∣ Nat.card φ.range := by
    have hd := Subgroup.index_dvd_of_le hNC; rwa [hCidx, Subgroup.index_ker] at hd
  have hdvd3 : 3 ∣ Nat.card φ.range := by
    obtain ⟨q, hqQ, hqnN⟩ := IsConcreteLE.not_le_iff_exists.mp fun hQN ↦
      hQ_notNorm (Subgroup.normal_of_le_center (hQN.trans hNZ))
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ((orderOf_map_dvd φ q).trans
      (hQcard ▸ Subgroup.orderOf_dvd_natCard (Q : Subgroup G) hqQ))
    have hk0 : k ≠ 0 := fun h0 ↦
      hqnN <| MonoidHom.mem_ker.mpr <| orderOf_eq_one_iff.mp (by rw [hk, h0, pow_zero])
    exact (hk ▸ dvd_pow_self 3 hk0).trans
      (Subgroup.orderOf_coe (⟨φ q, q, rfl⟩ : φ.range) ▸ orderOf_dvd_natCard _)
  have hdvd12 : 12 ∣ Nat.card φ.range :=
    (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd hdvd4 hdvd3
  have hdvd24 : Nat.card φ.range ∣ 24 := hperm24 ▸ Subgroup.card_subgroup_dvd_card φ.range
  have hne24 : Nat.card φ.range ≠ 24 := fun h24 ↦ by
    have hsurj : Function.Surjective φ := MonoidHom.range_eq_top.mp
      (Subgroup.eq_top_of_card_eq _ (h24.trans hperm24.symm))
    have hMidx : (C.map φ).index = 4 := by
      rw [← Subgroup.index_comap_of_surjective (C.map φ) hsurj, Subgroup.comap_map_eq,
        sup_of_le_left hNC, hCidx]
    have hMcard : Nat.card (C.map φ) = 6 := by
      have hm := (C.map φ).card_mul_index; rw [hMidx, hperm24] at hm; omega
    have hCmap_cyc : IsCyclic (C.map φ) := isCyclic_of_surjective
      ((φ.comp C.subtype).codRestrict (C.map φ) fun x ↦ ⟨x.1, x.2, rfl⟩)
      fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨y, hy⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hCmap_cyc
    have hord6 : orderOf y.1 = 6 := by rw [Subgroup.orderOf_coe, hy, hMcard]
    have hlcm := (Equiv.Perm.lcm_cycleType y.1).symm
    rcases perm_fin4_cycleType y.1 with h | h | h | h | h <;> rw [h] at hlcm <;> simp_all
  have hrng12 : Nat.card φ.range = 12 := by
    have := Nat.le_of_dvd (by decide) hdvd24; obtain ⟨k, hk⟩ := hdvd12
    have := Nat.card_pos (α := φ.range); have hk1 : k = 1 := by omega
    rw [hk, hk1, mul_one]
  exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    (by have hm := φ.range.card_mul_index; rw [hrng12, hperm24] at hm; omega)

private lemma a4_bound_of_sum_rel {G : Type*} [Group G] [Finite G] {a b : ℕ}
    (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hcard : Nat.card G = 2 ^ a * 3 ^ b) {C N : Subgroup G}
    [IsCyclic C] (hCcard : Nat.card C = 2 ^ (a - 2) * 3 ^ b) (hNcyc : IsCyclic N)
    (hNcard : Nat.card N = 2 ^ (a - 2) * 3 ^ (b - 1)) {U : Fin 4 → Subgroup G}
    {V : Fin 3 → Subgroup G} (hU_conj : ∀ i : Fin 4, Nonempty (U i ≃* C))
    (hV_card : ∀ j : Fin 3, Nat.card (V j) = 2 * Nat.card N)
    (hsum : Monoid.elementOrderSum G + 6 * Monoid.elementOrderSum N =
      ∑ i : Fin 4, Monoid.elementOrderSum (U i) + ∑ j : Fin 3, Monoid.elementOrderSum (V j)) :
    Group.normalizedElementOrderSum G ≤ 7 / 24 +
      (9 / 8) / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) +
      (1 / 12) / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) - (1 / 4) /
      ((Nat.cyclicElementOrderSum (2 ^ a) : ℚ) * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
  let S (m : ℕ) : ℚ := Nat.cyclicElementOrderSum m; have h23 : Nat.Coprime 2 3 := by decide
  have hU_sum : ∀ i, Monoid.elementOrderSum (U i) =
      Nat.cyclicElementOrderSum (2 ^ (a - 2)) * Nat.cyclicElementOrderSum (3 ^ b) := fun i ↦
    let ⟨e⟩ := hU_conj i; by rw [Monoid.elementOrderSum_congr e, IsCyclic.elementOrderSum_eq C,
      hCcard, (h23.pow (a - 2) b).cyclicElementOrderSum_mul]
  have hV_sum : ∀ j, Monoid.elementOrderSum (V j) ≤
      Nat.cyclicElementOrderSum (2 ^ (a - 1)) * Nat.cyclicElementOrderSum (3 ^ (b - 1)) :=
    fun j ↦ by
      have hcardV : Nat.card (V j) = 2 ^ (a - 1) * 3 ^ (b - 1) := by
        rw [hV_card j, hNcard, show 2 ^ (a - 1) = 2 * 2 ^ (a - 2) by
          rw [← pow_succ', show a - 2 + 1 = a - 1 by omega]]; ring
      have hle := Monoid.elementOrderSum_le_cyclicElementOrderSum (V j)
      rwa [hcardV, (h23.pow (a - 1) (b - 1)).cyclicElementOrderSum_mul] at hle
  have hN_sum : Monoid.elementOrderSum N =
      Nat.cyclicElementOrderSum (2 ^ (a - 2)) * Nat.cyclicElementOrderSum (3 ^ (b - 1)) := by
    rw [IsCyclic.elementOrderSum_eq N, hNcard, (h23.pow (a - 2) (b - 1)).cyclicElementOrderSum_mul]
  have hq : (Monoid.elementOrderSum G : ℚ) + 6 * (S (2 ^ (a - 2)) * S (3 ^ (b - 1))) ≤
      4 * (S (2 ^ (a - 2)) * S (3 ^ b)) + 3 * (S (2 ^ (a - 1)) * S (3 ^ (b - 1))) := by
    have h1 : ∑ j : Fin 3, Monoid.elementOrderSum (V j) ≤ 3 *
        (Nat.cyclicElementOrderSum (2 ^ (a - 1)) * Nat.cyclicElementOrderSum (3 ^ (b - 1))) :=
      (Finset.sum_le_sum fun j _ ↦ hV_sum j).trans_eq (by simp)
    have h2 : ∑ i : Fin 4, Monoid.elementOrderSum (U i) = 4 *
        (Nat.cyclicElementOrderSum (2 ^ (a - 2)) * Nat.cyclicElementOrderSum (3 ^ b)) := by
      simp [hU_sum]
    have hnat : Monoid.elementOrderSum G + 6 * Monoid.elementOrderSum N ≤
        4 * (Nat.cyclicElementOrderSum (2 ^ (a - 2)) * Nat.cyclicElementOrderSum (3 ^ b)) +
          3 * (Nat.cyclicElementOrderSum (2 ^ (a - 1)) * Nat.cyclicElementOrderSum (3 ^ (b - 1))) :=
      by linarith [hsum, h1, h2]
    have hcast : (Monoid.elementOrderSum G : ℚ) + 6 * (Monoid.elementOrderSum N : ℚ) ≤
        4 * (S (2 ^ (a - 2)) * S (3 ^ b)) + 3 * (S (2 ^ (a - 1)) * S (3 ^ (b - 1))) := by
      dsimp only [S]; exact_mod_cast hnat
    rwa [hN_sum, Nat.cast_mul] at hcast
  have hGcyc : (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) = S (2 ^ a) * S (3 ^ b) := by
    rw [hcard, (h23.pow a b).cyclicElementOrderSum_mul]; push_cast; rfl
  have hpos : ∀ m, 0 < m → S m ≠ 0 :=
    fun _ hm ↦ (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos hm)).ne'
  have h2a0 := hpos (2 ^ a) (pow_pos (by decide) a)
  have h3b0 := hpos (3 ^ b) (pow_pos (by decide) b)
  have hA1 := lemma1_pred Nat.prime_two (by omega : 1 ≤ a); norm_num at hA1
  have hA2 := lemma1_pred_two Nat.prime_two ha2; norm_num at hA2
  have hB1 := lemma1_pred Nat.prime_three hb1; norm_num at hB1
  calc Group.normalizedElementOrderSum G
      ≤ (4 * (S (2 ^ (a - 2)) * S (3 ^ b)) + 3 * (S (2 ^ (a - 1)) * S (3 ^ (b - 1))) -
          6 * (S (2 ^ (a - 2)) * S (3 ^ (b - 1)))) / (S (2 ^ a) * S (3 ^ b)) := by
          rw [Group.normalizedElementOrderSum_def, hGcyc]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 4 * (S (2 ^ (a - 2)) / S (2 ^ a)) +
          3 * (S (2 ^ (a - 1)) / S (2 ^ a)) * (S (3 ^ (b - 1)) / S (3 ^ b)) -
          6 * (S (2 ^ (a - 2)) / S (2 ^ a)) * (S (3 ^ (b - 1)) / S (3 ^ b)) := by
          field_simp [h2a0, h3b0]
    _ = _ := by rw [hA1, hA2, hB1]; ring

private lemma a4_structure {G : Type*} [Group G] [Finite G]
    (hmin : minCyclicIndex G = 4) (hpf : (Nat.card G).primeFactors = {2, 3})
    (P : Sylow 3 G) (hPnot : ¬ (P : Subgroup G).Normal) :
    let a := (Nat.card G).factorization 2; let b := (Nat.card G).factorization 3
    ∃ (_ : 2 ≤ a) (_ : 1 ≤ b), Nat.card G = 2 ^ a * 3 ^ b ∧
      ∃ (C : Subgroup G) (_ : IsCyclic C) (Q : Sylow 3 G)
        (φA : G →* alternatingGroup (Fin 4)) (U : Fin 4 → Subgroup G) (V : Fin 3 → Subgroup G),
        Nat.card C = 2 ^ (a - 2) * 3 ^ b ∧ (Q : Subgroup G) ≤ C ∧ Function.Surjective φA ∧
          φA.ker ≤ C ∧ φA.ker ≤ Subgroup.center G ∧ Nat.card φA.ker = 2 ^ (a - 2) * 3 ^ (b - 1) ∧
          (a4Stab 0).comap φA = C ∧ (∀ i : Fin 4, Nonempty (U i ≃* C)) ∧
          (∀ j : Fin 3, φA.ker ≤ V j ∧ Nat.card (V j) = 2 * Nat.card φA.ker) ∧
          Group.normalizedElementOrderSum G ≤ 7 / 24 +
            (9 / 8) / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) +
            (1 / 12) / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) - (1 / 4) /
            ((Nat.cyclicElementOrderSum (2 ^ a) : ℚ) * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) ∧
          Monoid.elementOrderSum G + 6 * Monoid.elementOrderSum φA.ker =
            ∑ i : Fin 4, Monoid.elementOrderSum (U i) +
              ∑ j : Fin 3, Monoid.elementOrderSum (V j) := by
  classical
  have hposG := Nat.card_pos (α := G)
  have hcard : Nat.card G = 2 ^ (Nat.card G).factorization 2 *
      3 ^ (Nat.card G).factorization 3 := by
    have hp := Nat.prod_primeFactors_pow_factorization hposG.ne'
    rwa [hpf, Finset.prod_pair (by decide)] at hp
  have hb1 : 1 ≤ (Nat.card G).factorization 3 := Nat.prime_three.factorization_pos_of_dvd hposG.ne'
    (Nat.dvd_of_mem_primeFactors (by simp [hpf]))
  set a := (Nat.card G).factorization 2; set b := (Nat.card G).factorization 3
  have ha2 : 2 ≤ a := by
    have hd := ((by decide : Nat.Coprime 4 3).pow_right b).dvd_of_dvd_mul_right
      (hmin ▸ hcard ▸ minCyclicIndex_dvd_card G)
    rwa [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hd
  have h2a_split : 2 ^ a = 2 ^ (a - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.sub_add_cancel ha2]
  have h3b_split : 3 ^ b = 3 ^ (b - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hb1]
  obtain ⟨C, hCcyc, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G; rw [hmin] at hCidx
  have hCcard : Nat.card C = 2 ^ (a - 2) * 3 ^ b := by
    have hm := C.card_mul_index; rw [hCidx, hcard, h2a_split, mul_right_comm] at hm
    exact Nat.mul_right_cancel (by decide : 0 < 4) hm
  obtain ⟨Q₀, hQ₀⟩ := exists_subgroup_card_eq_of_isCyclic (C := C)
    ⟨2 ^ (a - 2), by rw [hCcard, mul_comm]⟩
  have hQC : Q₀.map C.subtype ≤ C := Subgroup.map_subtype_le Q₀
  have hQcard : Nat.card (Q₀.map C.subtype) = 3 ^ b :=
    (card_mapHom C.subtype C.subtype_injective Q₀).trans hQ₀
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Q, hQ_eq⟩ := syl_ofCard Nat.prime_two (by decide) (hcard.trans (mul_comm _ _)) hQcard
  have hQ_notNorm : ¬ (Q : Subgroup G).Normal := fun hQn ↦ by
    let _ := Sylow.unique_of_normal Q hQn
    exact hPnot ((congrArg Sylow.toSubgroup (Subsingleton.elim P Q)) ▸ hQn)
  have hC_le_norm : C ≤ Subgroup.normalizer (Q : Set G) := le_trans
    (fun c hc x hx ↦ let _ := hCcyc.commGroup; congrArg Subtype.val
      (mul_comm (⟨x, hQC (hQ_eq ▸ hx)⟩ : C) ⟨c, hc⟩)) (Subgroup.centralizer_le_normalizer _)
  have hnorm_idx : (Subgroup.normalizer (Q : Set G)).index = 4 := by
    have hd := hCidx ▸ Subgroup.index_dvd_of_le hC_le_norm
    have hmod : (Subgroup.normalizer (Q : Set G)).index % 3 = 1 := by
      simpa [Nat.ModEq, Sylow.card_eq_index_normalizer Q] using card_sylow_modEq_one 3 G
    have hne1 : (Subgroup.normalizer (Q : Set G)).index ≠ 1 := fun h1 ↦
      hQ_notNorm (Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
    have := Nat.le_of_dvd (by decide) hd; have := Nat.pos_of_dvd_of_pos hd (by decide); omega
  have hnorm_eq : Subgroup.normalizer (Q : Set G) = C :=
    eq_of_le_idx hC_le_norm (hCidx.trans hnorm_idx.symm)
  obtain ⟨e₀⟩ : Nonempty (Sylow 3 G ≃ Fin 4) := ⟨Finite.equivFinOfCardEq
    (by rw [Sylow.card_eq_index_normalizer Q, hnorm_eq, hCidx])⟩
  let eS : Sylow 3 G ≃ Fin 4 := e₀.trans (Equiv.swap (e₀ Q) 0)
  let φ := (eS.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (Sylow 3 G))
  have hNC : φ.ker ≤ C := fun x hx ↦ hnorm_eq ▸ Sylow.smul_eq_iff_mem_normalizer.mp (by
    simpa [φ] using congrArg (fun σ : Equiv.Perm (Fin 4) ↦ eS.symm (σ (eS Q)))
      (MonoidHom.mem_ker.mp hx))
  have hNZ := a4_ker_le_center hCcyc hCidx (hQ_eq ▸ hQC) (hQ_eq ▸ hQcard) hQ_notNorm hnorm_eq eS
  have hrng_eq := a4_range_eq_alternating hCcyc hCidx (hQ_eq ▸ hQcard) hQ_notNorm φ hNC hNZ
  let φA : G →* alternatingGroup (Fin 4) :=
    φ.codRestrict (alternatingGroup (Fin 4)) fun g ↦ hrng_eq ▸ MonoidHom.mem_range.mpr ⟨g, rfl⟩
  have hsurjA : Function.Surjective φA := fun ⟨σ, hσ⟩ ↦
    let ⟨g, hg⟩ := MonoidHom.mem_range.mp (hrng_eq.symm ▸ hσ); ⟨g, Subtype.ext hg⟩
  have hker_eq : φA.ker = φ.ker := by ext g; exact Subtype.ext_iff
  have halt12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have hker_cardA : Nat.card φA.ker = 2 ^ (a - 2) * 3 ^ (b - 1) := by
    have hm := φA.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurjA, Subgroup.card_top, halt12,
      hcard, h2a_split, h3b_split] at hm
    exact Nat.mul_right_cancel (by decide : 0 < 12) (hm.trans (by ring))
  have hstab_eq : ∀ i : Fin 4, (a4Stab i).comap φA =
      Subgroup.normalizer ((eS.symm i : Sylow 3 G) : Set G) := fun i ↦ by
    ext g; change (eS.permCongrHom (MulAction.toPermHom G (Sylow 3 G) g)) i = i ↔ _
    rw [← Sylow.smul_eq_iff_mem_normalizer, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      MulAction.toPermHom_apply, MulAction.toPerm_apply]
    exact ⟨fun h ↦ by simpa using congrArg eS.symm h, fun h ↦ by simp [h]⟩
  have hstab0 : (a4Stab 0).comap φA = C := by
    have h0 : eS Q = 0 := by simp [eS]
    rw [hstab_eq 0, ← h0, eS.symm_apply_apply, hnorm_eq]
  let _ := Fintype.ofFinite G; let N := φA.ker; let U (i : Fin 4) := (a4Stab i).comap φA
  let V (j : Fin 3) := (Subgroup.zpowers (a4Inv j)).comap φA
  have hU_conj : ∀ i, Nonempty (U i ≃* C) := fun i ↦ by
    obtain ⟨x, hx⟩ : eS.symm i ∈ MulAction.orbit G (eS.symm 0) := by
      rw [Sylow.orbit_eq_top]; trivial
    have hconj : U i = C.map (MulAut.conj x).toMonoidHom := by
      ext g; dsimp only [U]; rw [hstab_eq i, ← hstab0, hstab_eq 0, Subgroup.mem_map]
      simp only [← Sylow.smul_eq_iff_mem_normalizer, ← hx, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      exact ⟨fun hg ↦ ⟨x⁻¹ * g * x, by rw [mul_smul, mul_smul, hg, inv_smul_smul], by group⟩,
        fun ⟨c, hc, hcg⟩ ↦ by rw [← hcg, mul_smul, mul_smul, inv_smul_smul, hc]⟩
    exact ⟨(MulEquiv.subgroupCongr hconj).trans
      (Subgroup.equivMapOfInjective C _ (MulAut.conj x).injective).symm⟩
  have hV_props : ∀ j, N ≤ V j ∧ Nat.card (V j) = 2 * Nat.card N := fun j ↦ by
    have hNV : N ≤ V j := fun x hx ↦ by
      change φA x ∈ Subgroup.zpowers _; rw [MonoidHom.mem_ker.mp hx]; exact Subgroup.one_mem _
    have hL : Nat.card (Subgroup.zpowers (a4Inv j)) = 2 := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (a4Inv_sq j) (a4Inv_ne_one j)
    let ψj : V j →* Subgroup.zpowers (a4Inv j) := (φA.comp (V j).subtype).codRestrict _ (·.2)
    have hsurj_j : Function.Surjective ψj := fun ⟨σ, hσ⟩ ↦ let ⟨g, hg⟩ := hsurjA σ
      ⟨⟨g, by change φA g ∈ Subgroup.zpowers (a4Inv j); rw [hg]; exact hσ⟩, Subtype.ext hg⟩
    have hidx : (N.subgroupOf (V j)).index = 2 := by
      rw [← show ψj.ker = N.subgroupOf (V j) by ext ⟨x, _⟩; exact Subtype.ext_iff,
        Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj_j, Subgroup.card_top, hL]
    exact ⟨hNV, by
      have hm := (N.subgroupOf (V j)).card_mul_index
      rw [card_subOf hNV, hidx, mul_comm] at hm; exact hm.symm⟩
  have hsum : Monoid.elementOrderSum G + 6 * Monoid.elementOrderSum N =
      ∑ i : Fin 4, Monoid.elementOrderSum (U i) + ∑ j : Fin 3, Monoid.elementOrderSum (V j) := by
    rw [Monoid.elementOrderSum_eq_sum, eos_ite N]; simp_rw [eos_ite (U _), eos_ite (V _)]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset G)),
      Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset G)),
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hgN : g ∈ N
    · have hNU : ∀ i, g ∈ U i := fun i ↦ by
        change φA g ∈ a4Stab i; rw [MonoidHom.mem_ker.mp hgN]; exact (a4Stab i).one_mem
      simp [hgN, hNU, fun j ↦ (hV_props j).1 hgN]; ring
    · have hne1 : φA g ≠ 1 := fun h1 ↦ hgN (MonoidHom.mem_ker.mpr h1)
      rcases a4_cover_trichotomy (φA g) hne1 with ⟨⟨i, hi, hu⟩, hno⟩ | ⟨hno, j, hj, hu⟩
      · have hi' : ∀ i', g ∈ U i' ↔ i' = i := fun i' ↦ ⟨hu i', fun h ↦ h ▸ hi⟩
        have hnv : ∀ j, g ∉ V j := fun j h ↦
          hno j (((mem_zpowers_a4Inv_iff j _).mp h).resolve_left hne1)
        simp [hgN, hnv, hi']
      · have hnu : ∀ i, g ∉ U i := fun i hi ↦ hno i hi
        have hj' : ∀ j', g ∈ V j' ↔ j' = j := fun j' ↦
          ⟨fun h ↦ hu j' (((mem_zpowers_a4Inv_iff j' _).mp h).resolve_left hne1),
           fun h ↦ by change φA g ∈ Subgroup.zpowers _; rw [h, hj]; exact Subgroup.mem_zpowers _⟩
        simp [hgN, hnu, hj']
  have hbound := a4_bound_of_sum_rel ha2 hb1 hcard hCcard
    (Subgroup.isCyclic_of_le (hker_eq ▸ hNC)) hker_cardA hU_conj (fun j ↦ (hV_props j).2) hsum
  exact ⟨ha2, hb1, hcard, C, hCcyc, Q, φA, U, V, hCcard, hQ_eq ▸ hQC, hsurjA,
    hker_eq ▸ hNC, hker_eq ▸ hNZ, hker_cardA, hstab0, hU_conj, hV_props, hbound, hsum⟩

end A4Helpers

section Lemma7

/-- **Equation `\label{A4}`** (`Largesum.tex:566`): if $G$ is a finite $\{2, 3\}$-group with
minimum cyclic-subgroup index $4$ and a non-normal Sylow $3$-subgroup, then $|G| = 2^a 3^b$ with
$a \ge 2$, $b \ge 1$ and
$\psi'(G) \le \frac{7}{24} + \frac{9}{8 \psi(2^a)} + \frac{1}{12 \psi(3^b)} -
\frac{1}{4 \psi(2^a) \psi(3^b)}$. -/
theorem lemma7_eq_a4_bound {G : Type*} [Group G] [Finite G]
    (hmin : minCyclicIndex G = 4) (hpf : (Nat.card G).primeFactors = {2, 3})
    (P : Sylow 3 G) (hPnot : ¬ (P : Subgroup G).Normal) :
    ∃ a b : ℕ, 2 ≤ a ∧ 1 ≤ b ∧ Nat.card G = 2 ^ a * 3 ^ b ∧
      Group.normalizedElementOrderSum G ≤
        7 / 24 + (9 / 8) / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) +
          (1 / 12) / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) -
          (1 / 4) / ((Nat.cyclicElementOrderSum (2 ^ a) : ℚ) *
            (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
  obtain ⟨ha2, hb1, hcard, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbound, _⟩ :=
    a4_structure hmin hpf P hPnot
  exact ⟨_, _, ha2, hb1, hcard, hbound⟩

private def evalZ2 (u v x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (if x.1 = 0 then 0 else u) + (if x.2 = 0 then 0 else v)

private lemma z2_aut_cube_classify : ∀ u v : ZMod 2 × ZMod 2,
    evalZ2 u v (evalZ2 u v (evalZ2 u v (1, 0))) = (1, 0) →
    evalZ2 u v (evalZ2 u v (evalZ2 u v (0, 1))) = (0, 1) →
    ¬ (u = (1, 0) ∧ v = (0, 1)) →
    (u = (0, 1) ∧ v = (1, 1)) ∨ (u = (1, 1) ∧ v = (1, 0)) := by decide

private lemma v4_aut_eq_cycle_or_inv (α : MulAut V4) (hcube : α ^ 3 = 1) (hne1 : α ≠ 1) :
    α = v4CycleAut ∨ α = v4CycleAut⁻¹ := by
  let e₁ : V4 := (.ofAdd 1, 1); let e₂ : V4 := (1, .ofAdd 1)
  let t (p : V4) : ZMod 2 × ZMod 2 := (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  let f (z : ZMod 2 × ZMod 2) : V4 := (.ofAdd z.1, .ofAdd z.2)
  have hft : ∀ p, f (t p) = p := fun ⟨_, _⟩ ↦ rfl
  have hx01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hα_eval : ∀ (β : MulAut V4) (z : ZMod 2 × ZMod 2),
      t (β (f z)) = evalZ2 (t (β e₁)) (t (β e₂)) z := fun β ⟨x, y⟩ ↦ by
    have hm : f (x, y) = (if x = 0 then 1 else e₁) * (if y = 0 then 1 else e₂) := by
      rcases hx01 x with rfl | rfl <;> rcases hx01 y with rfl | rfl <;> rfl
    rw [hm, map_mul]; rcases hx01 x with rfl | rfl <;> rcases hx01 y with rfl | rfl <;>
      simp only [↓reduceIte, map_one, one_mul, mul_one, Prod.fst_mul, Prod.snd_mul,
        toAdd_mul, add_zero, zero_add, t, e₁, e₂, evalZ2] <;> rfl
  have h_ext : ∀ β γ : MulAut V4, t (β e₁) = t (γ e₁) → t (β e₂) = t (γ e₂) → β = γ :=
    fun β γ h1 h2 ↦ MulEquiv.ext fun p ↦ by
      have h := congrArg f ((hα_eval β (t p)).trans (by rw [h1, h2, ← hα_eval γ (t p)]))
      rwa [hft, hft] at h
  have hstep : ∀ p : V4, t (α p) = evalZ2 (t (α e₁)) (t (α e₂)) (t p) :=
    fun p ↦ by conv_lhs => rw [← hft p, hα_eval]
  let E := evalZ2 (t (α e₁)) (t (α e₂))
  have h3_1 : E (E (E (1, 0))) = (1, 0) := by
    dsimp only [E]
    rw [show (1, 0) = t e₁ from rfl, ← hstep e₁, ← hstep (α e₁), ← hstep (α (α e₁))]
    exact congrArg t (by simpa [pow_succ, MulAut.mul_apply] using DFunLike.congr_fun hcube e₁)
  have h3_2 : E (E (E (0, 1))) = (0, 1) := by
    dsimp only [E]
    rw [show (0, 1) = t e₂ from rfl, ← hstep e₂, ← hstep (α e₂), ← hstep (α (α e₂))]
    exact congrArg t (by simpa [pow_succ, MulAut.mul_apply] using DFunLike.congr_fun hcube e₂)
  have hne_pair : ¬ (t (α e₁) = (1, 0) ∧ t (α e₂) = (0, 1)) := fun ⟨h1, h2⟩ ↦ hne1 (h_ext α 1 h1 h2)
  have hv1 : t (v4CycleAut e₁) = (0, 1) := by simp [t, e₁, v4CycleAut_apply]
  have hv2 : t (v4CycleAut e₂) = (1, 1) := by simp [t, e₂, v4CycleAut_apply]
  have hvinv1 : t (v4CycleAut⁻¹ e₁) = (1, 1) := by
    have h : v4CycleAut (.ofAdd 1, .ofAdd 1) = e₁ := by
      simp only [v4CycleAut_apply, e₁]
      exact Prod.ext rfl (Multiplicative.toAdd.injective (by decide : (1 + 1 : ZMod 2) = 0))
    rw [← h, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]; rfl
  have hvinv2 : t (v4CycleAut⁻¹ e₂) = (1, 0) := by
    have h : v4CycleAut e₁ = e₂ := by simp [e₁, e₂, v4CycleAut_apply]
    rw [← h, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]; rfl
  rcases z2_aut_cube_classify (t (α e₁)) (t (α e₂)) h3_1 h3_2 hne_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (h_ext α v4CycleAut (h1.trans hv1.symm) (h2.trans hv2.symm))
  · exact Or.inr (h_ext α v4CycleAut⁻¹ (h1.trans hvinv1.symm) (h2.trans hvinv2.symm))

/-- **Lemma 7** (`\label{Lv}`, `Largesum.tex:546-578`): if $G$ is a finite $\{2, 3\}$-group with
minimum cyclic-subgroup index $4$, non-normal Sylow $3$-subgroup, and $\psi'(G) \ge 1/3$, then
$|G| = 4 \cdot 3^b$ ($b \ge 1$), $G \simeq^* (C_2 \times C_2) \rtimes C_{3^b}$ with the cycling
order-$3$ action, and $\psi'(G) = \frac{13}{33} + \frac{2}{33 \psi(3^b)}$. -/
theorem lemma7_index_four_two_three {G : Type*} [Group G] [Finite G]
    (hmin : minCyclicIndex G = 4) (hpf : (Nat.card G).primeFactors = {2, 3})
    (P : Sylow 3 G) (hPnot : ¬ (P : Subgroup G).Normal)
    (hpsi : 1 / 3 ≤ Group.normalizedElementOrderSum G) :
    ∃ (b : ℕ) (hb : 1 ≤ b), Nat.card G = 4 * 3 ^ b ∧ Nonempty (G ≃* V4SemidirectCyclic b hb) ∧
      Group.normalizedElementOrderSum G =
        13 / 33 + (2 / 33) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
  classical
  obtain ⟨ha2, hb1, hcard, C, hCcyc, Q, φA, U, V, hCcard, hQC, hsurjA, hNC, hNZ,
    hNcard, hstab0, hU_conj, hV_props, hbound, hsum⟩ := a4_structure hmin hpf P hPnot
  set a := (Nat.card G).factorization 2; set b := (Nat.card G).factorization 3
  have ha_eq2 : a = 2 := by
    by_contra hne
    have hx43 : (43 : ℚ) ≤ Nat.cyclicElementOrderSum (2 ^ a) := by
      exact_mod_cast (show Nat.cyclicElementOrderSum (2 ^ 3) = 43 by
        rw [Nat.prime_two.cyclicElementOrderSum_pow 3]; norm_num) ▸
        Nat.cyclicElementOrderSum_mono_dvd (Nat.pow_dvd_pow 2 (by omega)) (pow_pos (by decide) a)
    have hy7 : (7 : ℚ) ≤ Nat.cyclicElementOrderSum (3 ^ b) := by
      exact_mod_cast (show Nat.cyclicElementOrderSum (3 ^ 1) = 7 by simp) ▸
        Nat.cyclicElementOrderSum_mono_dvd (Nat.pow_dvd_pow 3 hb1) (pow_pos (by decide) b)
    set x := (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)
    set y := (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)
    have hmul := mul_le_mul_of_nonneg_left (hpsi.trans hbound)
      (by positivity : (0 : ℚ) ≤ 24 * x * y)
    field_simp [show x ≠ 0 by linarith, show y ≠ 0 by linarith] at hmul
    have hprod : (80 : ℚ) ≤ (x - 27) * (y - 2) :=
      (by norm_num : (80 : ℚ) = (43 - 27) * (7 - 2)).symm ▸
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hGcard4 : Nat.card G = 4 * 3 ^ b := by rw [hcard, ha_eq2]; norm_num
  have hCcard' : Nat.card C = 3 ^ b := by rw [hCcard, ha_eq2]; simp
  have hNcard' : Nat.card φA.ker = 3 ^ (b - 1) := by rw [hNcard, ha_eq2]; simp
  have hpsi_val : Group.normalizedElementOrderSum G =
      13 / 33 + (2 / 33) * (1 / (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
    have hU_sum : ∀ i, Monoid.elementOrderSum (U i) = Nat.cyclicElementOrderSum (3 ^ b) :=
      fun i ↦ let ⟨e⟩ := hU_conj i
        by rw [Monoid.elementOrderSum_congr e, IsCyclic.elementOrderSum_eq C, hCcard']
    have hV_sum : ∀ j, Monoid.elementOrderSum (V j) =
        3 * Nat.cyclicElementOrderSum (3 ^ (b - 1)) := fun j ↦ by
      obtain ⟨hNV, hcardV⟩ := hV_props j
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let S : Sylow 2 (V j) := default
      have hScard : Nat.card (S : Subgroup (V j)) = 2 :=
        (syl_card (p := 2) (q := 3) (a := 1) (b := b - 1) Nat.prime_three (by decide)
          (by rw [hcardV, hNcard', pow_one]) S).trans (pow_one 2)
      have hcop : (Nat.card (φA.ker.subgroupOf (V j))).Coprime (Nat.card (S : Subgroup (V j))) := by
        rw [card_subOf hNV, hNcard', hScard]; exact (by decide : Nat.Coprime 3 2).pow_left _
      have hNV_idx : (φA.ker.subgroupOf (V j)).index = 2 := by
        have hm := (φA.ker.subgroupOf (V j)).card_mul_index; rw [card_subOf hNV, hcardV] at hm
        exact Nat.mul_left_cancel (Nat.card_pos (α := φA.ker)) (hm.trans (mul_comm _ _))
      have hNV_norm : (φA.ker.subgroupOf (V j)).Normal :=
        ⟨fun x hx u ↦ φA.normal_ker.conj_mem x.1 hx u.1⟩
      have hVj_comm : IsMulCommutative (V j) :=
        have : IsCyclic (V j ⧸ φA.ker.subgroupOf (V j)) :=
          isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hNV_idx])
        MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
          (QuotientGroup.mk' (φA.ker.subgroupOf (V j)))
          (by rw [QuotientGroup.ker_mk']; exact fun x hx ↦ Subgroup.mem_center_iff.mpr fun y ↦
            Subtype.ext ((Subgroup.mem_center_iff.mp (hNZ hx)) y.1))
      have : (S : Subgroup (V j)).Normal :=
        ⟨fun x hx y ↦ by simpa [hVj_comm.is_comm.comm y x] using hx⟩
      let eVj := (Subgroup.mulEquivProdOfNormalIsComplement (Subgroup.isComplement'_of_coprime
        (by rw [card_subOf hNV, hNcard', hScard, hcardV, hNcard', mul_comm]) hcop)).symm
      have : IsCyclic φA.ker := Subgroup.isCyclic_of_le hNC
      have : IsCyclic (φA.ker.subgroupOf (V j)) := isCyclic_of_surjective
        (Subgroup.subgroupOfEquivOfLe hNV).symm (Subgroup.subgroupOfEquivOfLe hNV).symm.surjective
      have : IsCyclic (S : Subgroup (V j)) := isCyclic_of_prime_card hScard
      rw [Monoid.elementOrderSum_congr eVj, Monoid.elementOrderSum_prod_of_coprime hcop,
        IsCyclic.elementOrderSum_eq (φA.ker.subgroupOf (V j)),
        IsCyclic.elementOrderSum_eq (S : Subgroup (V j)),
        card_subOf hNV, hNcard', hScard, Nat.cyclicElementOrderSum_two, mul_comm]
    have hsumQ : (Monoid.elementOrderSum G : ℚ) = 4 * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) +
        3 * (Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ) := by
      have hQ : (Monoid.elementOrderSum G : ℚ) + 6 * (Monoid.elementOrderSum φA.ker : ℚ) =
          (∑ i : Fin 4, (Monoid.elementOrderSum (U i) : ℚ)) +
            ∑ j : Fin 3, (Monoid.elementOrderSum (V j) : ℚ) := by exact_mod_cast hsum
      have hN_sum : Monoid.elementOrderSum φA.ker = Nat.cyclicElementOrderSum (3 ^ (b - 1)) := by
        have := Subgroup.isCyclic_of_le hNC; rw [IsCyclic.elementOrderSum_eq φA.ker, hNcard']
      simp only [hU_sum, hV_sum, hN_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hQ
      push_cast at hQ; linarith
    have hGcyc : (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) =
        11 * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) := by
      have h4 : Nat.cyclicElementOrderSum 4 = 11 := by
        simpa using Nat.prime_two.cyclicElementOrderSum_pow 2
      rw [hGcard4, ((by decide : Nat.Coprime 4 3).pow_right b).cyclicElementOrderSum_mul, h4]
      push_cast; rfl
    have hB1 := lemma1_pred Nat.prime_three hb1; norm_num at hB1
    have hposB : (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos (by decide) b))).ne'
    calc Group.normalizedElementOrderSum G
        = (4 * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ) +
            3 * (Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ)) /
            (11 * (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by
          rw [Group.normalizedElementOrderSum_def, hGcyc, hsumQ]
      _ = 4 / 11 + 3 / 11 * ((Nat.cyclicElementOrderSum (3 ^ (b - 1)) : ℚ) /
            (Nat.cyclicElementOrderSum (3 ^ b) : ℚ)) := by field_simp [hposB]
      _ = _ := by rw [hB1]; ring
  let K4 := alternatingGroup.kleinFour (Fin 4)
  have hK4_norm : K4.Normal := alternatingGroup.normal_kleinFour (by simp)
  have hK4_card : Nat.card K4 = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
  let W : Subgroup G := K4.comap φA
  have hWNorm : W.Normal := Subgroup.Normal.comap hK4_norm φA
  have hNW : φA.ker ≤ W := fun x hx ↦ by
    change φA x ∈ K4; rw [MonoidHom.mem_ker.mp hx]; exact K4.one_mem
  let φW : W →* K4 := (φA.comp W.subtype).codRestrict K4 fun x ↦ x.2
  have hφW_surj : Function.Surjective φW := fun ⟨σ, hσ⟩ ↦
    let ⟨g, hg⟩ := hsurjA σ; ⟨⟨g, by rw [Subgroup.mem_comap, hg]; exact hσ⟩, Subtype.ext hg⟩
  have hφW_ker : φW.ker = φA.ker.subgroupOf W := by ext ⟨x, _⟩; exact Subtype.ext_iff
  have hW_card : Nat.card W = 4 * 3 ^ (b - 1) := by
    have hm := (φA.ker.subgroupOf W).card_mul_index
    rw [← hφW_ker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hφW_surj, Subgroup.card_top,
      hK4_card, hφW_ker, card_subOf hNW, hNcard', mul_comm] at hm; exact hm.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let V₀ : Sylow 2 W := default
  have hV₀_card : Nat.card (V₀ : Subgroup W) = 4 :=
    syl_card (a := 2) Nat.prime_three (by decide) (by rw [hW_card]; rfl) V₀
  let V_sub : Subgroup G := (V₀ : Subgroup W).map W.subtype
  have hV_le_W : V_sub ≤ W := Subgroup.map_subtype_le (V₀ : Subgroup W)
  have hV_card : Nat.card V_sub = 4 := (card_mapHom W.subtype W.subtype_injective _).trans hV₀_card
  have hcompl_W : (V₀ : Subgroup W).IsComplement' φW.ker := Subgroup.isComplement'_of_coprime
    (by rw [hV₀_card, hφW_ker, card_subOf hNW, hNcard', hW_card])
    (by rw [hV₀_card, hφW_ker, card_subOf hNW, hNcard']
        exact (by decide : Nat.Coprime 4 3).pow_right (b - 1))
  let eVK4 : V_sub ≃* K4 := (Subgroup.equivMapOfInjective _ _ W.subtype_injective).symm.trans <|
    MulEquiv.ofBijective (φW.comp (V₀ : Subgroup W).subtype) <| by
      let _ := Fintype.ofFinite (V₀ : Subgroup W); let _ := Fintype.ofFinite K4
      refine (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨(injective_iff_map_eq_one _).mpr fun ⟨v, hv⟩ h1 ↦ Subtype.ext <| Subgroup.mem_bot.mp
          ((disjoint_iff.mp hcompl_W.disjoint) ▸
            Subgroup.mem_inf.mpr ⟨hv, MonoidHom.mem_ker.mpr h1⟩),
        by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hV₀_card, hK4_card]⟩
  have : IsKleinFour K4 := alternatingGroup.kleinFour_isKleinFour (by simp)
  obtain ⟨eK4⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := K4) (G₂ := Multiplicative (ZMod 2 × ZMod 2))
  let eV : V_sub ≃* V4 := (eVK4.trans eK4).trans v4MulEquiv
  have hV₀_norm : (V₀ : Subgroup W).Normal := ⟨fun u hu w ↦ by
    obtain ⟨⟨v, z⟩, hvz⟩ := hcompl_W.surjective w
    have hz_ker : z.1.1 ∈ φA.ker := Subgroup.mem_subgroupOf.mp (hφW_ker ▸ z.2)
    have hz_w : z.1 * u * z.1⁻¹ = u :=
      Subtype.ext (by simp [(Subgroup.mem_center_iff.mp (hNZ hz_ker) u.1).symm])
    have hconj : w * u * w⁻¹ = v.1 * u * v.1⁻¹ := by
      calc w * u * w⁻¹ = v.1 * (z.1 * u * z.1⁻¹) * v.1⁻¹ := by rw [← hvz]; group
        _ = v.1 * u * v.1⁻¹ := by rw [hz_w]
    rw [hconj]; exact (V₀ : Subgroup W).mul_mem ((V₀ : Subgroup W).mul_mem v.2 hu)
      ((V₀ : Subgroup W).inv_mem v.2)⟩
  have hV_norm : V_sub.Normal := ⟨fun x hx g ↦ by
    let _ := Sylow.unique_of_normal V₀ hV₀_norm; let gConj : G →* G := (MulAut.conj g).toMonoidHom
    have hleW : V_sub.map gConj ≤ W := fun _ ⟨y, hy, h⟩ ↦ h ▸ hWNorm.conj_mem y (hV_le_W hy) g
    have hcard_conj : Nat.card ((V_sub.map gConj).subgroupOf W) = 4 := by
      rw [card_subOf hleW, card_mapHom gConj (MulAut.conj g).injective _, hV_card]
    obtain ⟨V'₀, hV'₀⟩ := syl_ofCard (p := 2) (a := 2) Nat.prime_three (by decide)
      (by rw [hW_card]; rfl) hcard_conj
    have heq := congrArg (Subgroup.map W.subtype)
      (congrArg Sylow.toSubgroup (Subsingleton.elim V'₀ V₀))
    rw [hV'₀, Subgroup.map_subgroupOf_eq_of_le hleW] at heq
    have hmem : g * x * g⁻¹ ∈ V_sub.map gConj := ⟨x, hx, rfl⟩; rwa [heq] at hmem⟩
  let Q_sub : Subgroup G := (Q : Subgroup G)
  have hQ_card : Nat.card Q_sub = 3 ^ b := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact syl_card Nat.prime_two (by decide) (by rw [hcard, ha_eq2, mul_comm]) Q
  have hQ_cyc : IsCyclic Q_sub := Subgroup.isCyclic_of_le hQC
  have hVQ_compl : V_sub.IsComplement' Q_sub := Subgroup.isComplement'_of_coprime
    (by rw [hV_card, hQ_card, hGcard4])
    (by rw [hV_card, hQ_card]; exact (by decide : Nat.Coprime 4 3).pow_right b)
  have hVQ_inf : V_sub ⊓ Q_sub = ⊥ := disjoint_iff.mp hVQ_compl.disjoint
  let eQ : Q_sub ≃* Multiplicative (ZMod (3 ^ b)) := hQ_card ▸ (zmodCyclicMulEquiv hQ_cyc).symm
  let q₀ : Q_sub := eQ.symm (Multiplicative.ofAdd 1)
  let conjAut : G →* MulAut V4 := conjAutIso V_sub hV_norm eV
  have hconj_eq : ∀ g (v : V_sub), (eV.symm (conjAut g (eV v)) : G) = g * v.1 * g⁻¹ :=
    fun g v ↦ conjAutIso_apply V_sub hV_norm eV g v
  let α := conjAut q₀.1
  have hq₀_cube_N : q₀.1 ^ 3 ∈ φA.ker := by
    have hq₀C : φA q₀.1 ∈ a4Stab 0 := by rw [← Subgroup.mem_comap, hstab0]; exact hQC q₀.2
    exact MonoidHom.mem_ker.mpr <| (map_pow φA q₀.1 3).symm ▸ a4_stab0_cube_eq_one (φA q₀.1) hq₀C
  have hα_cube : α ^ 3 = 1 := MulEquiv.ext fun x ↦ by
    have hq3_comm := (Subgroup.mem_center_iff.mp (hNZ hq₀_cube_N) (eV.symm x).1).symm
    change (conjAut q₀.1 ^ 3) x = x; rw [← map_pow]
    apply eV.symm.injective; apply Subtype.ext; conv_lhs => rw [← eV.apply_symm_apply x]
    rw [hconj_eq, hq3_comm, mul_inv_cancel_right]
  have hα_ne1 : α ≠ 1 := fun h1 ↦ by
    have hq_comm_V : ∀ v : V_sub, q₀.1 * v.1 = v.1 * q₀.1 := fun v ↦ by
      have h := congrArg (fun x ↦ (eV.symm x : G)) (DFunLike.congr_fun h1 (eV v))
      rw [hconj_eq, MulAut.one_apply, eV.symm_apply_apply] at h
      exact (eq_mul_inv_iff_mul_eq.mp h.symm).symm
    have hq₀Z : q₀.1 ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
      obtain ⟨⟨v, q'⟩, hvq'⟩ := hVQ_compl.surjective g
      have hqq' : q'.1 * q₀.1 = q₀.1 * q'.1 :=
        let _ := hQ_cyc.commGroup; congrArg Subtype.val (mul_comm q' q₀)
      rw [← hvq', mul_assoc, hqq', ← mul_assoc, ← hq_comm_V v, mul_assoc]
    have hQ_le_Z : Q_sub ≤ Subgroup.center G := fun x hx ↦ by
      let k := (Multiplicative.toAdd (eQ ⟨x, hx⟩)).val
      have he : eQ ⟨x, hx⟩ = (Multiplicative.ofAdd (1 : ZMod (3 ^ b))) ^ k :=
        Multiplicative.toAdd.injective (by simp [k, nsmul_eq_mul])
      have hxpow : x = q₀.1 ^ k := congrArg (fun z : Q_sub ↦ (z : G))
        ((eQ.symm_apply_apply ⟨x, hx⟩).symm.trans (by rw [he, map_pow]))
      exact hxpow ▸ (Subgroup.center G).pow_mem hq₀Z k
    let _ := Sylow.unique_of_normal Q (Subgroup.normal_of_le_center hQ_le_Z)
    exact hPnot ((congrArg Sylow.toSubgroup (Subsingleton.elim P Q)) ▸
      Subgroup.normal_of_le_center hQ_le_Z)
  obtain ⟨qHom, hqHom_inj, hqHom_range, hqHom_act⟩ :
      ∃ qHom : Multiplicative (ZMod (3 ^ b)) →* G, Function.Injective qHom ∧
        (∀ y, qHom y ∈ Q_sub) ∧
        conjAut (qHom (Multiplicative.ofAdd (1 : ZMod (3 ^ b)))) = v4CycleAut := by
    rcases v4_aut_eq_cycle_or_inv α hα_cube hα_ne1 with hpos | hneg
    · exact ⟨Q_sub.subtype.comp eQ.symm.toMonoidHom,
        Q_sub.subtype_injective.comp eQ.symm.injective, fun y ↦ (eQ.symm y).2, hpos⟩
    · refine ⟨Q_sub.subtype.comp (eQ.symm.toMonoidHom.comp (zmodInvAut (3 ^ b)).toMonoidHom),
        Q_sub.subtype_injective.comp (eQ.symm.injective.comp (zmodInvAut (3 ^ b)).injective),
        fun y ↦ (eQ.symm _).2, ?_⟩
      have hq : (Q_sub.subtype.comp (eQ.symm.toMonoidHom.comp
          (zmodInvAut (3 ^ b)).toMonoidHom)) (Multiplicative.ofAdd 1) = q₀.1⁻¹ := by simp [q₀]
      rw [hq, map_inv, show conjAut q₀.1 = α from rfl, hneg, inv_inv]
  let e_sem : V4SemidirectCyclic b hb1 →* G :=
    SemidirectProduct.lift (V_sub.subtype.comp eV.symm.toMonoidHom) qHom fun y ↦
      MonoidHom.ext fun x ↦ by
        have hy : y = (Multiplicative.ofAdd (1 : ZMod (3 ^ b))) ^ (Multiplicative.toAdd y).val :=
          Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
        have h := hconj_eq (qHom y) (eV.symm x); rw [eV.apply_symm_apply] at h
        have hact : v4CycleAction b hb1 y = conjAut (qHom y) := by
          rw [hy, map_pow, map_pow, v4CycleAction_ofAdd_one, ← hqHom_act, ← map_pow]
        change (eV.symm (v4CycleAction b hb1 y x) : G) = qHom y * (eV.symm x : G) * (qHom y)⁻¹
        rw [hact]; exact h
  have he_inj : Function.Injective e_sem := (injective_iff_map_eq_one e_sem).mpr fun ⟨x, y⟩ hxy ↦ by
    change (eV.symm x : G) * qHom y = 1 at hxy
    have hinf : (eV.symm x : G) ∈ V_sub ⊓ Q_sub :=
      ⟨(eV.symm x).2, (eq_inv_of_mul_eq_one_left hxy) ▸ Q_sub.inv_mem (hqHom_range y)⟩
    rw [hVQ_inf, Subgroup.mem_bot] at hinf; rw [hinf, one_mul] at hxy
    exact SemidirectProduct.ext (eV.symm.injective (Subtype.ext (by simpa using hinf)))
      (hqHom_inj (hxy.trans (map_one qHom).symm))
  have he_bij : Function.Bijective e_sem := by
    let eSemProd : V4SemidirectCyclic b hb1 ≃ V4 × Multiplicative (ZMod (3 ^ b)) :=
      ⟨fun g ↦ (g.left, g.right), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    let _ := Finite.of_equiv _ eSemProd.symm; let _ := Fintype.ofFinite (V4SemidirectCyclic b hb1)
    let _ := Fintype.ofFinite G
    refine (Fintype.bijective_iff_injective_and_card e_sem).mpr ⟨he_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr eSemProd,
      Nat.card_prod, Nat.card_prod]; simp_rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hGcard4]
  exact ⟨b, hb1, hGcard4, ⟨(MulEquiv.ofBijective e_sem he_bij).symm⟩, hpsi_val⟩

end Lemma7

end Papers.arxiv_2610_27846
