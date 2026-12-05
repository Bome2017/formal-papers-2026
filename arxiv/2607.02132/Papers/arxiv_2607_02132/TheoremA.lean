module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Exponent
public import Papers.arxiv_2607_02132.MinimalSets

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.GroupTheory.OrderOfElement
import Papers.arxiv_2607_02132.CyclicNegative
import Papers.arxiv_2607_02132.Lifting
import Papers.arxiv_2607_02132.PositiveGroups
import Papers.arxiv_2607_02132.RankTwoNegative

/-!
# Theorem A: Classification of Minimal $\mathcal{A}(G)$ for $\exp(G) \neq 3$

Proves **Theorem A** of Guoqing Wang, *The universal zero-sum invariant and weighted zero-sum for
infinite abelian groups II* (`arXiv:2607.02132v1`, Section 1): for every finite nonzero additive
abelian group $G$ with $\exp(G) \neq 3$, $\mathcal{A}(G)$ is a minimal set representing
Davenport's constant $\mathrm{D}(G)$ if and only if $G \simeq_+ \mathbb{Z}/4\mathbb{Z}$,
$G \simeq_+ \mathbb{Z}/5\mathbb{Z}$, or $G \simeq_+ (\mathbb{Z}/2\mathbb{Z})^r$ for some $r \ge 1$.

All declarations live strictly inside `namespace Papers.arxiv_2607_02132` under standard Lean
axioms.

## Main declarations

* `isMinimalDavenportSet_iff_of_exponent_ne_three`: **Theorem A**, full classification of minimal
  $\mathcal{A}(G)$ among finite nonzero abelian groups of exponent $\exp(G) \neq 3$.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 1):
* Theorem A — `isMinimalDavenportSet_iff_of_exponent_ne_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

section TheoremA

private noncomputable def zmodDvdHom {a b : ℕ} (hdvd : a ∣ b) : ZMod a →+ ZMod b :=
  let k := hdvd.choose
  have hk : b = a * k := hdvd.choose_spec
  ZMod.lift a ⟨zmultiplesHom (ZMod b) (k : ZMod b), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← hk,
      ZMod.natCast_self]⟩

private lemma zmodDvdHom_injective {a b : ℕ} (hb : 0 < b) (hdvd : a ∣ b) :
    Function.Injective (zmodDvdHom hdvd) := by
  let k := hdvd.choose
  have hk : b = a * k := hdvd.choose_spec
  have hk0 : (k : ℤ) ≠ 0 := fun h0 ↦ by
    have hk' : k = 0 := Int.ofNat.inj h0
    rw [hk', mul_zero] at hk; exact hb.ne' hk
  rw [zmodDvdHom, ZMod.lift_injective]
  intro m hm
  rw [zmultiplesHom_apply, zsmul_eq_mul] at hm
  have hdvd_b : (b : ℤ) ∣ m * (k : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨q, hq⟩ := hdvd_b
  refine ⟨q, mul_right_cancel₀ hk0 ?_⟩
  have hb_int : (b : ℤ) = (a : ℤ) * (k : ℤ) := by exact_mod_cast hk
  calc m * (k : ℤ) = (b : ℤ) * q := hq
    _ = ((a : ℤ) * (k : ℤ)) * q := by rw [hb_int]
    _ = ((a : ℤ) * q) * (k : ℤ) := by ring

private lemma injective_prod_pi_zmod {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    {i₀ i₁ : Fin r} (hne : i₀ ≠ i₁) {a b : ℕ} (ha_dvd : a ∣ d i₀) (hb_dvd : b ∣ d i₁) :
    ∃ f : ZMod a × ZMod b →+ (∀ i : Fin r, ZMod (d i)), Function.Injective f := by
  classical
  let ι₀ := zmodDvdHom ha_dvd
  let ι₁ := zmodDvdHom hb_dvd
  let f : ZMod a × ZMod b →+ (∀ i : Fin r, ZMod (d i)) :=
    { toFun := fun p ↦ Pi.single i₀ (ι₀ p.1) + Pi.single i₁ (ι₁ p.2)
      map_zero' := by simp
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.single_add, add_add_add_comm] }
  refine ⟨f, (injective_iff_map_eq_zero f).mpr fun ⟨x, y⟩ hxy ↦ ?_⟩
  have h0 := congrFun hxy i₀
  have h1 := congrFun hxy i₁
  simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.zero_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm, add_zero, zero_add]
    at h0 h1
  have hx : x = 0 := (zmodDvdHom_injective (hd i₀) ha_dvd) (h0.trans (map_zero ι₀).symm)
  have hy : y = 0 := (zmodDvdHom_injective (hd i₁) hb_dvd) (h1.trans (map_zero ι₁).symm)
  exact Prod.ext hx hy

/-- **Theorem A** (`arXiv:2607.02132v1`, Section 1): for every finite nonzero additive abelian
group $G$ with $\exp(G) \neq 3$, $\mathcal{A}(G)$ is a minimal set representing Davenport's
constant $\mathrm{D}(G)$ if and only if $G \simeq_+ \mathbb{Z}/4\mathbb{Z}$,
$G \simeq_+ \mathbb{Z}/5\mathbb{Z}$, or $G \simeq_+ (\mathbb{Z}/2\mathbb{Z})^r$ for some
$r \ge 1$. -/
theorem isMinimalDavenportSet_iff_of_exponent_ne_three
    {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G]
    (hexp : AddMonoid.exponent G ≠ 3) :
    IsMinimalDavenportSet G (minimalZeroSumSequences G) ↔
      Nonempty (G ≃+ ZMod 4) ∨ Nonempty (G ≃+ ZMod 5) ∨
        ∃ r : ℕ, 1 ≤ r ∧ Nonempty (G ≃+ (Fin r → ZMod 2)) := by
  refine ⟨fun hmin ↦ ?_, fun hcls ↦ ?_⟩
  · have hmin' :=
      (isMinimalDavenportSet_minimalZeroSumSequences_iff_forall_diff_singleton G).mp hmin
    let d := invariantFactors G
    have hd_ne : d ≠ [] := mt invariantFactors_eq_nil_iff.mp (not_subsingleton G)
    have hd_chain := isInvariantFactorChain_invariantFactors G
    have hlast : d.getLast hd_ne = AddMonoid.exponent G :=
      getLast_invariantFactors_eq_exponent hd_ne
    have hexp_gt1 : 1 < AddMonoid.exponent G := AddMonoid.one_lt_exponent
    obtain ⟨e₀⟩ := nonempty_addEquiv_invariantFactors G
    rcases (by omega : AddMonoid.exponent G = 2 ∨ AddMonoid.exponent G = 4 ∨
        AddMonoid.exponent G = 5 ∨ 6 ≤ AddMonoid.exponent G) with
      hm2 | hm4 | hm5 | hm6
    · have hd2 : ∀ i : Fin d.length, d[i] = 2 := fun i ↦ by
        have h1 : 1 < d[i] := hd_chain.one_lt (List.getElem_mem i.2)
        have hdvd : d[i] ∣ 2 := hm2 ▸ hlast ▸ hd_chain.dvd_getLast hd_ne (List.getElem_mem i.2)
        have hle := Nat.le_of_dvd (by decide) hdvd
        omega
      let e : G ≃+ (Fin d.length → ZMod 2) :=
        e₀.trans (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hd2 i)).toAddEquiv)
      exact Or.inr (Or.inr ⟨d.length, List.length_pos_iff.mpr hd_ne, ⟨e⟩⟩)
    · by_cases hlen : d.length ≤ 1
      · have hlen1 : d.length = 1 := Nat.le_antisymm hlen (List.length_pos_iff.mpr hd_ne)
        let idx0 : Fin d.length := ⟨0, by omega⟩
        have hd0 : d[idx0] = 4 := by
          have := List.getLast_eq_getElem hd_ne
          rw [hlast, hm4] at this
          simpa [idx0, hlen1] using this.symm
        let e1 : (∀ i : Fin d.length, ZMod d[i]) ≃+ ZMod d[idx0] :=
          { toFun := fun f ↦ f idx0
            invFun := fun x i ↦ ZMod.ringEquivCongr (congrArg (d[·]) (Fin.ext (by omega))) x
            left_inv := fun f ↦ funext fun i ↦ by
              have hi : i = idx0 := Fin.ext (by omega)
              subst hi; simp
            right_inv := fun x ↦ by simp
            map_add' := fun _ _ ↦ rfl }
        exact Or.inl ⟨e₀.trans (e1.trans (ZMod.ringEquivCongr hd0).toAddEquiv)⟩
      · have hlen2 : 2 ≤ d.length := by omega
        let i₀ : Fin d.length := ⟨d.length - 2, by omega⟩
        let i₁ : Fin d.length := ⟨d.length - 1, by omega⟩
        have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
        have hdi₁ : d[i₁] = 4 := by
          simpa [i₁, hm4] using (List.getLast_eq_getElem hd_ne).symm.trans hlast
        have hdi₀_dvd : 2 ∣ d[i₀] := by
          have h1 : 1 < d[i₀] := hd_chain.one_lt (List.getElem_mem i₀.2)
          have h2 : d[i₀] ∣ 4 :=
            hm4 ▸ hlast ▸ hd_chain.dvd_getLast hd_ne (List.getElem_mem i₀.2)
          have hle : d[i₀] ≤ 4 := Nat.le_of_dvd (by decide) h2
          rcases (by omega : d[i₀] = 2 ∨ d[i₀] = 3 ∨ d[i₀] = 4) with h | h | h
          · rw [h]
          · rw [h] at h2; exact absurd h2 (by decide)
          · rw [h]; decide
        obtain ⟨f₀, hf₀⟩ := injective_prod_pi_zmod
          (fun i ↦ hd_chain.pos (List.getElem_mem i.2)) hne hdi₀_dvd (dvd_of_eq hdi₁.symm)
        let f : ZMod 2 × ZMod 4 →+ G := e₀.symm.toAddMonoidHom.comp f₀
        have hf : Function.Injective f := e₀.symm.injective.comp hf₀
        obtain ⟨W, hW, hcard, hsums, hnoniso⟩ := zmod_two_prod_zmod_four_lifting_witness
        have heq := universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one_injective
          f hf hW hcard hsums hnoniso
        have hWf : W.map f ∈ minimalZeroSumSequences G := by
          rw [mem_minimalZeroSumSequences, isMinimalZeroSum_map_injective_iff f hf]
          exact mem_minimalZeroSumSequences.mp hW
        exact (hmin' (W.map f) hWf heq).elim
    · by_cases hlen : d.length ≤ 1
      · have hlen1 : d.length = 1 := Nat.le_antisymm hlen (List.length_pos_iff.mpr hd_ne)
        let idx0 : Fin d.length := ⟨0, by omega⟩
        have hd0 : d[idx0] = 5 := by
          have := List.getLast_eq_getElem hd_ne
          rw [hlast, hm5] at this
          simpa [idx0, hlen1] using this.symm
        let e1 : (∀ i : Fin d.length, ZMod d[i]) ≃+ ZMod d[idx0] :=
          { toFun := fun f ↦ f idx0
            invFun := fun x i ↦ ZMod.ringEquivCongr (congrArg (d[·]) (Fin.ext (by omega))) x
            left_inv := fun f ↦ funext fun i ↦ by
              have hi : i = idx0 := Fin.ext (by omega)
              subst hi; simp
            right_inv := fun x ↦ by simp
            map_add' := fun _ _ ↦ rfl }
        exact Or.inr (Or.inl ⟨e₀.trans (e1.trans (ZMod.ringEquivCongr hd0).toAddEquiv)⟩)
      · have hlen2 : 2 ≤ d.length := by omega
        let i₀ : Fin d.length := ⟨d.length - 2, by omega⟩
        let i₁ : Fin d.length := ⟨d.length - 1, by omega⟩
        have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
        have hdi₁ : d[i₁] = 5 := by
          simpa [i₁, hm5] using (List.getLast_eq_getElem hd_ne).symm.trans hlast
        have hdi₀ : d[i₀] = 5 := by
          have h1 : 1 < d[i₀] := hd_chain.one_lt (List.getElem_mem i₀.2)
          have h2 : d[i₀] ∣ 5 :=
            hm5 ▸ hlast ▸ hd_chain.dvd_getLast hd_ne (List.getElem_mem i₀.2)
          exact ((Nat.prime_five.eq_one_or_self_of_dvd _ h2)).resolve_left (by omega)
        obtain ⟨f₀, hf₀⟩ := injective_prod_pi_zmod
          (fun i ↦ hd_chain.pos (List.getElem_mem i.2)) hne
          (dvd_of_eq hdi₀.symm) (dvd_of_eq hdi₁.symm)
        let f : ZMod 5 × ZMod 5 →+ G := e₀.symm.toAddMonoidHom.comp f₀
        have hf : Function.Injective f := e₀.symm.injective.comp hf₀
        obtain ⟨W, hW, hcard, hsums, hnoniso⟩ := zmod_five_prod_zmod_five_lifting_witness
        have heq := universalZeroSumInvariant_sdiff_eq_davenportConstant_of_eq_sub_one_injective
          f hf hW hcard hsums hnoniso
        have hWf : W.map f ∈ minimalZeroSumSequences G := by
          rw [mem_minimalZeroSumSequences, isMinimalZeroSum_map_injective_iff f hf]
          exact mem_minimalZeroSumSequences.mp hW
        exact (hmin' (W.map f) hWf heq).elim
    · obtain ⟨g, hg⟩ :=
        AddMonoid.exists_addOrderOf_eq_exponent (AddMonoid.ExponentExists.of_finite (G := G))
      let m := AddMonoid.exponent G
      let f : ZMod m →+ G := ZMod.lift m ⟨zmultiplesHom G g, by
        rw [zmultiplesHom_apply, natCast_zsmul]; dsimp only [m]
        rw [← hg, addOrderOf_nsmul_eq_zero]⟩
      have hf : Function.Injective f := by
        rw [ZMod.lift_injective]
        intro k hk
        rw [zmultiplesHom_apply] at hk
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only [m]; rw [← hg]
        exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
      obtain ⟨W, hW, hsums, hno⟩ := exists_nonIsolatable_zmod_of_six_le hm6
      have heq := universalZeroSumInvariant_sdiff_eq_davenportConstant_of_injective
        f hf hW hsums hno
      have hWf : W.map f ∈ minimalZeroSumSequences G := by
        rw [mem_minimalZeroSumSequences, isMinimalZeroSum_map_injective_iff f hf]
        exact mem_minimalZeroSumSequences.mp hW
      exact (hmin' (W.map f) hWf heq).elim
  · rcases hcls with h4 | h5 | ⟨r, hr, ⟨e⟩⟩
    · obtain ⟨e⟩ := h4
      exact (isMinimalDavenportSet_minimalZeroSumSequences_iff_of_addEquiv e).mpr
        isMinimalDavenportSet_zmod_four
    · obtain ⟨e⟩ := h5
      exact (isMinimalDavenportSet_minimalZeroSumSequences_iff_of_addEquiv e).mpr
        isMinimalDavenportSet_zmod_five
    · exact (isMinimalDavenportSet_minimalZeroSumSequences_iff_of_addEquiv e).mpr
        (isMinimalDavenportSet_pi_zmod_two r hr)

end TheoremA

end Papers.arxiv_2607_02132
