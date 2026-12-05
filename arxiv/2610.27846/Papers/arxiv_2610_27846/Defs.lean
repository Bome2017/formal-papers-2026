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

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import Mathlib.Basic.Real.Basic

import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Alternating
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Core Definitions and Canonical Group Families for `arXiv:2610.27846`

Foundational predicates, group constructions, and classification families for Pálfy--Simonyi,
"Finite groups with large sum of element orders compared to cyclic groups" (`arXiv:2610.27846`).

## Main declarations

* `Papers.arxiv_2610_27846.NoCyclicSylowInCenter`: no cyclic Sylow $p$-subgroup for a prime
  $p \mid |G|$ is contained in $Z(G)$, with `MulEquiv` invariance and cyclic-factor reduction.
* `Papers.arxiv_2610_27846.minCyclicIndex`: minimum index of a cyclic subgroup of $G$, with
  existence witness, divisibility, and element-order upper bound.
* `Papers.arxiv_2610_27846.invUnit`, `Papers.arxiv_2610_27846.v4CycleAut`,
  `Papers.arxiv_2610_27846.v4CycleAction`, `Papers.arxiv_2610_27846.V4SemidirectCyclic`,
  `Papers.arxiv_2610_27846.zmodInvAut`, `Papers.arxiv_2610_27846.zmodTwoInvAction`,
  `Papers.arxiv_2610_27846.mod2InvAction`, `Papers.arxiv_2610_27846.C3SemidirectMod2`,
  `Papers.arxiv_2610_27846.quatInvAction`, `Papers.arxiv_2610_27846.ZModSemidirectQuaternion`:
  canonical semidirect-product realizations for Table 1 and Table 2.
* `Papers.arxiv_2610_27846.InTable1`, `Papers.arxiv_2610_27846.InTable2`: exact classification
  predicates for Table 1 and Table 2.
* `Papers.arxiv_2610_27846.psiPrimeSet`: the value set $\Psi' = \{\psi'(G) : G \text{ finite}\}
  \subseteq \mathbb{R}$.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 43--104 (`\section{Introduction}`): `NoCyclicSylowInCenter`, `psiPrimeSet`,
  `exists_mulEquiv_prod_noCyclicSylowInCenter_zmod`.
* Lines 114--129 (`\section{Introduction}`): `invUnit`, `v4CycleAction`, `V4SemidirectCyclic`,
  `mod2InvAction`, `C3SemidirectMod2`, `quatInvAction`, `ZModSemidirectQuaternion`.
* Lines 136--214 (`\label{main}`, Table 1 and Table 2): `InTable1`, `InTable2`.
* Line 285: `minCyclicIndex`.

## Formalization Notes

None in this module (Table 1 Row 12 range bound erratum is documented in `Preliminaries.lean`
and `MainTheorem.lean`).
-/

public section

namespace Papers.arxiv_2610_27846

/-! ### Standing Hypotheses and Minimum Cyclic Index -/

section StandingHypotheses

/-- Standing hypothesis from Section 1 (`Largesum.tex:104`, `137`): the center $Z(G)$ does not
contain any cyclic Sylow $p$-subgroup of $G$ for any prime $p \mid |G|$. -/
def NoCyclicSylowInCenter (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G,
    IsCyclic P → ¬ (P : Subgroup G) ≤ Subgroup.center G

/-- Definitional unfolding for `NoCyclicSylowInCenter`. -/
theorem noCyclicSylowInCenter_def (G : Type*) [Group G] :
    NoCyclicSylowInCenter G =
      (∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G,
        IsCyclic P → ¬ (P : Subgroup G) ≤ Subgroup.center G) := by
  rw [NoCyclicSylowInCenter]

/-- Characterization of `NoCyclicSylowInCenter`. -/
theorem noCyclicSylowInCenter_iff (G : Type*) [Group G] :
    NoCyclicSylowInCenter G ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ P : Sylow p G,
        IsCyclic P → ¬ (P : Subgroup G) ≤ Subgroup.center G := Iff.rfl

private theorem noCyclicSylowInCenter_congr_imp {A B : Type*} [Group A] [Group B]
    (f : A ≃* B) (hA : NoCyclicSylowInCenter A) : NoCyclicSylowInCenter B := by
  intro p hp hdvd P hP hle
  have hdvdA : p ∣ Nat.card A := (Nat.card_congr f.toEquiv).symm ▸ hdvd
  let Q : Sylow p A := P.comapOfInjective f.toMonoidHom f.injective
    (by rw [MonoidHom.range_eq_top.mpr f.surjective]; exact le_top)
  have hQcyc : IsCyclic Q := by
    let eQ : Q ≃* P :=
      { toFun := fun x ↦ ⟨f x.1, x.2⟩
        invFun := fun y ↦ ⟨f.symm y.1, by simp [Q]⟩
        left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }
    exact isCyclic_of_surjective eQ.symm eQ.symm.surjective
  refine hA p hp hdvdA Q hQcyc fun a ha ↦ ?_
  rw [Subgroup.mem_center_iff]
  intro g
  have hfg : f a ∈ Subgroup.center B := hle ha
  have heq := (Subgroup.mem_center_iff.mp hfg) (f g)
  exact f.injective (by simpa [map_mul] using heq)

/-- `NoCyclicSylowInCenter` is preserved under group isomorphism. -/
theorem NoCyclicSylowInCenter.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    NoCyclicSylowInCenter G ↔ NoCyclicSylowInCenter H :=
  ⟨noCyclicSylowInCenter_congr_imp e, noCyclicSylowInCenter_congr_imp e.symm⟩

/-- Every finite nontrivial group $G$ satisfying `NoCyclicSylowInCenter G` is non-cyclic. -/
theorem not_isCyclic_of_noCyclicSylowInCenter {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hZ : NoCyclicSylowInCenter G) : ¬ IsCyclic G := by
  intro hcyc
  have hgt : 1 < Nat.card G := Finite.one_lt_card
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime hgt.ne'
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hPcyc : IsCyclic P := inferInstance
  have hPZ : (P : Subgroup G) ≤ Subgroup.center G := fun x _ ↦
    Subgroup.mem_center_iff.mpr fun g ↦
      let _ : CommGroup G := IsCyclic.commGroup
      mul_comm g x
  exact hZ p hp (Nat.minFac_dvd _) P hPcyc hPZ

/-- Reduction by pulling out central cyclic Sylow subgroups (`Largesum.tex:103-104`): every
finite group $G$ decomposes as $G \simeq^* G_0 \times C_m$ where $G_0$ satisfies
`NoCyclicSylowInCenter G_0`, $\gcd(|G_0|, m) = 1$, and $\psi'(G) = \psi'(G_0)$. -/
theorem exists_mulEquiv_prod_noCyclicSylowInCenter_zmod.{u} :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
      ∃ (G₀ : Type u) (_ : Group G₀) (_ : Finite G₀) (m : ℕ),
        m ≠ 0 ∧ (Nat.card G₀).Coprime m ∧ NoCyclicSylowInCenter G₀ ∧
        Nonempty (G ≃* G₀ × Multiplicative (ZMod m)) ∧
        Group.normalizedElementOrderSum G = Group.normalizedElementOrderSum G₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard
    by_cases hZ : NoCyclicSylowInCenter G
    · refine ⟨G, inferInstance, inferInstance, 1, one_ne_zero, Nat.coprime_one_right _, hZ,
        ⟨⟨⟨fun g ↦ (g, 1), Prod.fst, fun _ ↦ rfl,
          fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 1 y)⟩,
          fun _ _ ↦ Prod.ext rfl (one_mul 1).symm⟩⟩, rfl⟩
    · rw [noCyclicSylowInCenter_iff] at hZ
      push Not at hZ
      obtain ⟨p, hp, hdvd, P, hPcyc, hPZ⟩ := hZ
      have : Fact p.Prime := ⟨hp⟩
      have hPnorm : (P : Subgroup G).Normal := Subgroup.normal_of_le_center hPZ
      have hcop : (Nat.card (P : Subgroup G)).Coprime (P : Subgroup G).index := by
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
        rw [hk]
        exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
      obtain ⟨H, hcompl⟩ := Subgroup.exists_right_complement'_of_coprime hcop
      have hHnorm : H.Normal := ⟨fun h hh g ↦ by
        obtain ⟨⟨x, y⟩, hxy⟩ := hcompl.surjective g
        have hxcomm : ∀ z : G, (x : G) * z = z * (x : G) := fun z ↦
          (Subgroup.mem_center_iff.mp (hPZ x.2) z).symm
        have hconj : g * h * g⁻¹ = (y : G) * h * (y : G)⁻¹ := by
          calc g * h * g⁻¹
              = (x : G) * ((y : G) * h * (y : G)⁻¹) * (x : G)⁻¹ := by
                rw [← hxy, mul_inv_rev]; group
            _ = (y : G) * h * (y : G)⁻¹ := by rw [hxcomm, mul_inv_cancel_right]
        rw [hconj]
        exact H.mul_mem (H.mul_mem y.2 hh) (H.inv_mem y.2)⟩
      have hPgt1 : 1 < Nat.card (P : Subgroup G) := by
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hk
          have := P.card_eq_multiplicity
          have hpos := hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
          have h1 : 1 = p ^ (Nat.card G).factorization p := hk.symm.trans this
          have := Nat.one_lt_pow hpos.ne' hp.one_lt
          omega
        rw [hk]
        exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow hk0 p)
      have hlag : Nat.card (P : Subgroup G) * Nat.card H = n := by
        have h1 : Nat.card (P : Subgroup G) * (P : Subgroup G).index = n := by
          rw [Subgroup.card_mul_index, hcard]
        have h2 : (P : Subgroup G).index = Nat.card H := by
          have eH : H ≃* G ⧸ (P : Subgroup G) :=
            MulEquiv.ofBijective ((QuotientGroup.mk' (P : Subgroup G)).comp H.subtype)
              (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcompl.symm)
          rw [Subgroup.index_eq_card, Nat.card_congr eH.toEquiv]
        rw [h2] at h1
        exact h1
      have hHlt : Nat.card H < n := by nlinarith [Nat.card_pos (α := H)]
      obtain ⟨G₀, _, _, m, hm0, hcopG₀m, hG₀Z, ⟨eH⟩, hpsiH⟩ := ih (Nat.card H) hHlt H rfl
      have : NeZero (Nat.card (P : Subgroup G)) := ⟨Nat.card_pos.ne'⟩
      have : NeZero m := ⟨hm0⟩
      have hcopPH : (Nat.card (P : Subgroup G)).Coprime (Nat.card H) := by
        have eH' : H ≃* G ⧸ (P : Subgroup G) :=
          MulEquiv.ofBijective ((QuotientGroup.mk' (P : Subgroup G)).comp H.subtype)
            (Subgroup.isComplement_subgroup_right_iff_bijective.mp hcompl.symm)
        rwa [Nat.card_congr eH'.toEquiv, ← Subgroup.index_eq_card]
      have hcopPm : (Nat.card (P : Subgroup G)).Coprime m := by
        have hHcard : Nat.card H = Nat.card G₀ * m := by
          rw [Nat.card_congr eH.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
            Nat.card_zmod]
        exact hcopPH.coprime_dvd_right ⟨Nat.card G₀, by rw [hHcard, mul_comm]⟩
      have hcopPG₀ : (Nat.card (P : Subgroup G)).Coprime (Nat.card G₀) := by
        have hHcard : Nat.card H = Nat.card G₀ * m := by
          rw [Nat.card_congr eH.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
            Nat.card_zmod]
        exact hcopPH.coprime_dvd_right ⟨m, hHcard⟩
      let eProd : (Multiplicative (ZMod m) × Multiplicative (ZMod (Nat.card (P : Subgroup G)))) ≃*
          Multiplicative (ZMod (m * Nat.card (P : Subgroup G))) :=
        let e1 : Multiplicative (ZMod m × ZMod (Nat.card (P : Subgroup G))) ≃*
            Multiplicative (ZMod m) × Multiplicative (ZMod (Nat.card (P : Subgroup G))) :=
          ⟨⟨fun x ↦ (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2),
            fun y ↦ .ofAdd (y.1.toAdd, y.2.toAdd), fun _ ↦ rfl, fun _ ↦ rfl⟩,
            fun _ _ ↦ rfl⟩
        e1.symm.trans (ZMod.chineseRemainder hcopPm.symm).toAddEquiv.toMultiplicative.symm
      let eP : (P : Subgroup G) ≃* Multiplicative (ZMod (Nat.card (P : Subgroup G))) :=
        (zmodCyclicMulEquiv hPcyc).symm
      let eG : G ≃* G₀ × Multiplicative (ZMod (m * Nat.card (P : Subgroup G))) :=
        (Subgroup.mulEquivProdOfNormalIsComplement hcompl).symm.trans
          ((eP.prodCongr eH).trans
            (MulEquiv.prodComm.trans
              (MulEquiv.prodAssoc.trans ((MulEquiv.refl G₀).prodCongr eProd))))
      have hpsiG : Group.normalizedElementOrderSum G = Group.normalizedElementOrderSum G₀ := by
        have hcop_tot : (Nat.card G₀).Coprime (m * Nat.card (P : Subgroup G)) :=
          hcopG₀m.mul_right hcopPG₀.symm
        have hcardC : Nat.card (Multiplicative (ZMod (m * Nat.card (P : Subgroup G)))) =
            m * Nat.card (P : Subgroup G) := by
          have : NeZero (m * Nat.card (P : Subgroup G)) := ⟨mul_ne_zero hm0 Nat.card_pos.ne'⟩
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        rw [Group.normalizedElementOrderSum_congr eG,
          Group.normalizedElementOrderSum_prod_of_coprime (by rwa [hcardC]),
          Group.normalizedElementOrderSum_multiplicative_zmod, mul_one]
      exact ⟨G₀, inferInstance, inferInstance, m * Nat.card (P : Subgroup G),
        mul_ne_zero hm0 Nat.card_pos.ne', hcopG₀m.mul_right hcopPG₀.symm, hG₀Z, ⟨eG⟩, hpsiG⟩

/-- The minimum index $c(G)$ of a cyclic subgroup of $G$ (`Largesum.tex:285`). -/
noncomputable def minCyclicIndex (G : Type*) [Group G] : ℕ :=
  sInf {c : ℕ | 0 < c ∧ ∃ C : Subgroup G, IsCyclic C ∧ C.index = c}

/-- Definitional unfolding for `minCyclicIndex`. -/
theorem minCyclicIndex_def (G : Type*) [Group G] :
    minCyclicIndex G = sInf {c : ℕ | 0 < c ∧ ∃ C : Subgroup G, IsCyclic C ∧ C.index = c} := by
  rw [minCyclicIndex]

/-- For every finite group $G$, there exists a cyclic subgroup $C \le G$ achieving
`C.index = minCyclicIndex G`. -/
theorem exists_isCyclic_index_eq_minCyclicIndex (G : Type*) [Group G] [Finite G] :
    ∃ C : Subgroup G, IsCyclic C ∧ C.index = minCyclicIndex G := by
  have hne : {c : ℕ | 0 < c ∧ ∃ C : Subgroup G, IsCyclic C ∧ C.index = c}.Nonempty :=
    ⟨Nat.card G, Nat.card_pos, ⊥, inferInstance, Subgroup.index_bot⟩
  exact (Nat.sInf_mem hne).2

/-- For every finite group $G$, `0 < minCyclicIndex G`. -/
theorem minCyclicIndex_pos (G : Type*) [Group G] [Finite G] : 0 < minCyclicIndex G := by
  have hne : {c : ℕ | 0 < c ∧ ∃ C : Subgroup G, IsCyclic C ∧ C.index = c}.Nonempty :=
    ⟨Nat.card G, Nat.card_pos, ⊥, inferInstance, Subgroup.index_bot⟩
  exact (Nat.sInf_mem hne).1

/-- For every finite group $G$ and every cyclic subgroup $C \le G$, `minCyclicIndex G ≤ C.index`. -/
theorem minCyclicIndex_le_index {G : Type*} [Group G] [Finite G] {C : Subgroup G}
    [hC : IsCyclic C] : minCyclicIndex G ≤ C.index := by
  refine Nat.sInf_le ⟨?_, C, hC, rfl⟩
  rw [Subgroup.index_eq_card]
  exact Nat.card_pos

/-- For every finite group $G$, `minCyclicIndex G ∣ Nat.card G`. -/
theorem minCyclicIndex_dvd_card (G : Type*) [Group G] [Finite G] :
    minCyclicIndex G ∣ Nat.card G := by
  obtain ⟨C, _, hC⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  exact hC ▸ C.index_dvd_card

/-- For every element $g$ of a finite group $G$, `orderOf g * minCyclicIndex G ≤ Nat.card G`. -/
theorem orderOf_mul_minCyclicIndex_le_card {G : Type*} [Group G] [Finite G] (g : G) :
    orderOf g * minCyclicIndex G ≤ Nat.card G := by
  have hle : minCyclicIndex G ≤ (Subgroup.zpowers g).index := minCyclicIndex_le_index
  have hmul : orderOf g * (Subgroup.zpowers g).index = Nat.card G := by
    rw [← Nat.card_zpowers g, Subgroup.card_mul_index]
  nlinarith [orderOf_pos g]

private theorem exists_isCyclic_index_eq_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (f : A ≃* B) {c : ℕ} (h : ∃ C : Subgroup A, IsCyclic C ∧ C.index = c) :
    ∃ D : Subgroup B, IsCyclic D ∧ D.index = c := by
  obtain ⟨C, hC, hCidx⟩ := h
  refine ⟨C.comap f.symm.toMonoidHom, ?_, ?_⟩
  · let eD : (C.comap f.symm.toMonoidHom) ≃* C :=
      { toFun := fun x ↦ ⟨f.symm x.1, x.2⟩
        invFun := fun y ↦ ⟨f y.1, by simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (f.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (f.symm_apply_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul f.symm x.1 y.1) }
    exact isCyclic_of_surjective eD.symm eD.symm.surjective
  · rw [Subgroup.index_comap_of_surjective C f.symm.surjective, hCidx]

/-- `minCyclicIndex` is preserved under group isomorphism. -/
theorem minCyclicIndex_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    minCyclicIndex G = minCyclicIndex H := by
  simp only [minCyclicIndex_def]
  congr 1
  ext c
  exact ⟨fun ⟨hc, hex⟩ ↦ ⟨hc, exists_isCyclic_index_eq_of_mulEquiv e hex⟩,
    fun ⟨hc, hex⟩ ↦ ⟨hc, exists_isCyclic_index_eq_of_mulEquiv e.symm hex⟩⟩

/-- `minCyclicIndex G = 1` if and only if $G$ is cyclic. -/
theorem minCyclicIndex_eq_one_iff (G : Type*) [Group G] [Finite G] :
    minCyclicIndex G = 1 ↔ IsCyclic G := by
  refine ⟨fun h1 ↦ ?_, fun hcyc ↦ ?_⟩
  · obtain ⟨C, hC, hCidx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
    have htop : C = ⊤ := Subgroup.index_eq_one.mp (hCidx.trans h1)
    have : IsCyclic (⊤ : Subgroup G) := htop ▸ hC
    exact isCyclic_of_surjective (Subgroup.topEquiv (G := G)).toMonoidHom
      (Subgroup.topEquiv (G := G)).surjective
  · have hge : 1 ≤ minCyclicIndex G := minCyclicIndex_pos G
    have hle : minCyclicIndex G ≤ (⊤ : Subgroup G).index := minCyclicIndex_le_index
    rw [Subgroup.index_top] at hle
    omega

end StandingHypotheses

/-! ### Canonical Group Constructions for Tables 1 and 2 -/

section GroupConstructions

/-- The inversion unit $-1 \in (\mathbb{Z}/m\mathbb{Z})^\times$ (`Largesum.tex:125-128`). -/
@[expose] def invUnit (m : ℕ) : (ZMod m)ˣ := -1

/-- Definitional equality for `invUnit`. -/
theorem invUnit_def (m : ℕ) : invUnit m = -1 := rfl

/-- `-1` has square `1` in `(ZMod m)ˣ`. -/
@[simp] theorem invUnit_sq (m : ℕ) : (invUnit m) ^ 2 = 1 := by
  simp [invUnit]

/-- `(-1) ^ (2 ^ a) = 1` in `(ZMod m)ˣ` for every $a \ge 1$. -/
theorem invUnit_pow_two_pow (m : ℕ) {a : ℕ} (ha : 1 ≤ a) : (invUnit m) ^ (2 ^ a) = 1 := by
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  rcases h2 with ⟨k, hk⟩
  rw [hk, pow_mul, invUnit_sq, one_pow]

private lemma zmod_two_left_inv_aux : ∀ a b : ZMod 2, b + (a + b) = a := by decide
private lemma zmod_two_right_inv_aux : ∀ a b : ZMod 2, (a + b) + a = b := by decide
private lemma zmod_two_cube_fst_aux :
    ∀ a b : ZMod 2, b + (a + b) = a := by decide
private lemma zmod_two_cube_snd_aux :
    ∀ a b : ZMod 2, a + b + (b + (a + b)) = b := by decide

/-- Order-$3$ cycling automorphism of $C_2 \times C_2$ sending $(x, y) \mapsto (y, x + y)$. -/
def v4CycleAut :
    MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) where
  toFun p := (p.2, Multiplicative.ofAdd (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2))
  invFun p := (Multiplicative.ofAdd (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2), p.1)
  left_inv p := by
    rcases p with ⟨x, y⟩
    refine Prod.ext (Multiplicative.toAdd.injective ?_) rfl
    exact zmod_two_left_inv_aux (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  right_inv p := by
    rcases p with ⟨x, y⟩
    refine Prod.ext rfl (Multiplicative.toAdd.injective ?_)
    exact zmod_two_right_inv_aux (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  map_mul' p q := by
    rcases p with ⟨x₁, y₁⟩; rcases q with ⟨x₂, y₂⟩
    refine Prod.ext rfl (Multiplicative.toAdd.injective ?_)
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, toAdd_ofAdd]; abel

/-- Evaluation of `v4CycleAut`. -/
@[simp] theorem v4CycleAut_apply (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    v4CycleAut p =
      (p.2, Multiplicative.ofAdd (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2)) := by
  rw [v4CycleAut]
  rfl

/-- `v4CycleAut ^ 3 = 1`. -/
@[simp] theorem v4CycleAut_cube : v4CycleAut ^ 3 = 1 := by
  ext p
  · rcases p with ⟨x, y⟩
    change Multiplicative.toAdd (v4CycleAut (v4CycleAut (v4CycleAut (x, y)))).1 =
      Multiplicative.toAdd x
    simp only [v4CycleAut_apply, toAdd_ofAdd]
    exact zmod_two_cube_fst_aux (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  · rcases p with ⟨x, y⟩
    change Multiplicative.toAdd (v4CycleAut (v4CycleAut (v4CycleAut (x, y)))).2 =
      Multiplicative.toAdd y
    simp only [v4CycleAut_apply, toAdd_ofAdd]
    exact zmod_two_cube_snd_aux (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private lemma v4CycleAut_zsmul_three_pow (b : ℕ) (hb : 1 ≤ b) :
    ((3 ^ b : ℕ) : ℤ) • Additive.ofMul v4CycleAut = 0 := by
  have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
  rcases h3 with ⟨k, hk⟩
  have hpow : v4CycleAut ^ (3 ^ b) = 1 := by rw [hk, pow_mul, v4CycleAut_cube, one_pow]
  rw [natCast_zsmul, ← ofMul_pow, hpow]; rfl

/-- Action of $C_{3^b}$ on $C_2 \times C_2$ via `v4CycleAut` for $b \ge 1$. -/
def v4CycleAction (b : ℕ) (hb : 1 ≤ b) :
    Multiplicative (ZMod (3 ^ b)) →*
      MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  (ZMod.lift (3 ^ b) ⟨zmultiplesHom _ (Additive.ofMul v4CycleAut),
    v4CycleAut_zsmul_three_pow b hb⟩).toMultiplicativeLeft

/-- Evaluation of `v4CycleAction` at the generator `Multiplicative.ofAdd 1`. -/
@[simp] theorem v4CycleAction_ofAdd_one (b : ℕ) (hb : 1 ≤ b) :
    v4CycleAction b hb (Multiplicative.ofAdd (1 : ZMod (3 ^ b))) = v4CycleAut := by
  have h := congrArg Additive.toMul (ZMod.lift_coe (3 ^ b) ⟨zmultiplesHom _ (Additive.ofMul
    v4CycleAut), v4CycleAut_zsmul_three_pow b hb⟩ (1 : ℤ))
  simpa [v4CycleAction] using h

/-- Semidirect product $(C_2 \times C_2) \rtimes C_{3^b}$ (`Largesum.tex:157`, `548`). -/
abbrev V4SemidirectCyclic (b : ℕ) (hb : 1 ≤ b) : Type :=
  (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ⋊[v4CycleAction b hb]
    Multiplicative (ZMod (3 ^ b))

/-- Inversion automorphism of $\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$. -/
def zmodInvAut (m : ℕ) : MulAut (Multiplicative (ZMod m)) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

/-- Evaluation of `zmodInvAut`. -/
@[simp] theorem zmodInvAut_apply (m : ℕ) (x : Multiplicative (ZMod m)) :
    zmodInvAut m x = x⁻¹ := by
  rw [zmodInvAut]
  rfl

/-- `zmodInvAut m` has square `1`. -/
@[simp] theorem zmodInvAut_sq (m : ℕ) : (zmodInvAut m) ^ 2 = 1 := by
  ext x; simp [zmodInvAut, sq]

/-- Action of $C_2$ on $C_m$ by inversion. -/
def zmodTwoInvAction (m : ℕ) :
    Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod m)) :=
  (ZMod.lift 2 ⟨zmultiplesHom _ (Additive.ofMul (zmodInvAut m)), by
    change (2 : ℤ) • Additive.ofMul (zmodInvAut m) = 0
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul, ← ofMul_pow, zmodInvAut_sq]
    rfl⟩).toMultiplicativeLeft

/-- Evaluation of `zmodTwoInvAction` at `Multiplicative.ofAdd 1`. -/
@[simp] theorem zmodTwoInvAction_ofAdd_one (m : ℕ) :
    zmodTwoInvAction m (Multiplicative.ofAdd (1 : ZMod 2)) = zmodInvAut m := by
  have h := congrArg Additive.toMul (ZMod.lift_coe 2 ⟨zmultiplesHom _ (Additive.ofMul
    (zmodInvAut m)), by
      change (2 : ℤ) • Additive.ofMul (zmodInvAut m) = 0
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul, ← ofMul_pow, zmodInvAut_sq]
      rfl⟩ (1 : ℤ))
  simpa [zmodTwoInvAction] using h

/-- Action of $M_{2^{k+3}}$ on $C_3$ via `SemidirectProduct.rightHom` and inversion. -/
def mod2InvAction (k : ℕ) :
    ModularMaximalCyclicGroup 2 k →* MulAut (Multiplicative (ZMod 3)) :=
  (zmodTwoInvAction 3).comp SemidirectProduct.rightHom

/-- Evaluation of `mod2InvAction`. -/
@[simp] theorem mod2InvAction_apply (k : ℕ) (g : ModularMaximalCyclicGroup 2 k) :
    mod2InvAction k g = zmodTwoInvAction 3 g.right := by
  rw [mod2InvAction]
  rfl

/-- Semidirect product $C_3 \rtimes M_{2^{k+3}}$ (`Largesum.tex:127`, `165`). -/
abbrev C3SemidirectMod2 (k : ℕ) : Type :=
  Multiplicative (ZMod 3) ⋊[mod2InvAction k] ModularMaximalCyclicGroup 2 k

/-- Action of $Q_{4k}$ on $C_m$ inverting on the coset of $x$. -/
def quatInvAction (m k : ℕ) :
    QuaternionGroup k →* MulAut (Multiplicative (ZMod m)) :=
  (zmodTwoInvAction m).comp (TauCeti.quaternionCosetParity k)

/-- Evaluation of `quatInvAction` on `QuaternionGroup.a i`. -/
@[simp] theorem quatInvAction_a (m k : ℕ) (i : ZMod (2 * k)) :
    quatInvAction m k (QuaternionGroup.a i) = 1 := by
  simp [quatInvAction, TauCeti.quaternionCosetParity_a]

/-- Evaluation of `quatInvAction` on `QuaternionGroup.xa i`. -/
@[simp] theorem quatInvAction_xa (m k : ℕ) (i : ZMod (2 * k)) :
    quatInvAction m k (QuaternionGroup.xa i) = zmodInvAut m := by
  simp [quatInvAction, TauCeti.quaternionCosetParity_xa]

/-- Semidirect product $C_m \rtimes Q_{4k}$ (`Largesum.tex:191`, `205`). -/
abbrev ZModSemidirectQuaternion (m k : ℕ) : Type :=
  Multiplicative (ZMod m) ⋊[quatInvAction m k] QuaternionGroup k

end GroupConstructions

/-! ### Table 1, Table 2, and Value Set $\Psi'$ -/

section TablesAndPsiSet

/-- A finite group $G$ belongs to one of the $12$ infinite families of Table 1
(`Largesum.tex:141-174`). -/
def InTable1 (G : Type*) [Group G] : Prop :=
  (∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 1 ≤ b),
    Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
      SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∨
  (∃ a : ℕ, 2 ≤ a ∧
    Nonempty (G ≃* Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2))) ∨
  (∃ a : ℕ, 4 ≤ a ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (a - 3))) ∨
  (∃ (a : ℕ) (ha : 1 ≤ a),
    Nonempty (G ≃* SplitMetacyclicGroup 5 (2 ^ a) (invUnit 5) (invUnit_pow_two_pow 5 ha))) ∨
  (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
  (∃ (a : ℕ) (ha : 1 ≤ a),
    Nonempty (G ≃* SplitMetacyclicGroup 7 (2 ^ a) (invUnit 7) (invUnit_pow_two_pow 7 ha))) ∨
  (∃ (a : ℕ) (ha : 1 ≤ a),
    Nonempty (G ≃* SplitMetacyclicGroup 9 (2 ^ a) (invUnit 9) (invUnit_pow_two_pow 9 ha))) ∨
  (∃ a : ℕ, 2 ≤ a ∧ Nonempty (G ≃* Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3)) ∨
  (∃ a : ℕ, 4 ≤ a ∧ Nonempty (G ≃* C3SemidirectMod2 (a - 3))) ∨
  (∃ b : ℕ, 2 ≤ b ∧
    Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
  (∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))) ∨
  (∃ m : ℕ, 11 ≤ m ∧ Odd m ∧ Nonempty (G ≃* DihedralGroup m))

/-- Definitional unfolding for `InTable1`. -/
theorem inTable1_def (G : Type*) [Group G] :
    InTable1 G =
      ((∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 1 ≤ b),
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
          SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∨
      (∃ a : ℕ, 2 ≤ a ∧
        Nonempty (G ≃* Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2))) ∨
      (∃ a : ℕ, 4 ≤ a ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (a - 3))) ∨
      (∃ (a : ℕ) (ha : 1 ≤ a),
        Nonempty (G ≃* SplitMetacyclicGroup 5 (2 ^ a) (invUnit 5) (invUnit_pow_two_pow 5 ha))) ∨
      (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      (∃ (a : ℕ) (ha : 1 ≤ a),
        Nonempty (G ≃* SplitMetacyclicGroup 7 (2 ^ a) (invUnit 7) (invUnit_pow_two_pow 7 ha))) ∨
      (∃ (a : ℕ) (ha : 1 ≤ a),
        Nonempty (G ≃* SplitMetacyclicGroup 9 (2 ^ a) (invUnit 9) (invUnit_pow_two_pow 9 ha))) ∨
      (∃ a : ℕ, 2 ≤ a ∧ Nonempty (G ≃* Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3)) ∨
      (∃ a : ℕ, 4 ≤ a ∧ Nonempty (G ≃* C3SemidirectMod2 (a - 3))) ∨
      (∃ b : ℕ, 2 ≤ b ∧
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
      (∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))) ∨
      (∃ m : ℕ, 11 ≤ m ∧ Odd m ∧ Nonempty (G ≃* DihedralGroup m))) := by
  rw [InTable1]

/-- Characterization of `InTable1`. -/
theorem inTable1_iff (G : Type*) [Group G] :
    InTable1 G ↔
      (∃ (a b : ℕ) (ha : 1 ≤ a) (_ : 1 ≤ b),
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) ×
          SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))) ∨
      (∃ a : ℕ, 2 ≤ a ∧
        Nonempty (G ≃* Multiplicative (ZMod (2 ^ (a - 1))) × Multiplicative (ZMod 2))) ∨
      (∃ a : ℕ, 4 ≤ a ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (a - 3))) ∨
      (∃ (a : ℕ) (ha : 1 ≤ a),
        Nonempty (G ≃* SplitMetacyclicGroup 5 (2 ^ a) (invUnit 5) (invUnit_pow_two_pow 5 ha))) ∨
      (∃ (b : ℕ) (hb : 1 ≤ b), Nonempty (G ≃* V4SemidirectCyclic b hb)) ∨
      (∃ (a : ℕ) (ha : 1 ≤ a),
        Nonempty (G ≃* SplitMetacyclicGroup 7 (2 ^ a) (invUnit 7) (invUnit_pow_two_pow 7 ha))) ∨
      (∃ (a : ℕ) (ha : 1 ≤ a),
        Nonempty (G ≃* SplitMetacyclicGroup 9 (2 ^ a) (invUnit 9) (invUnit_pow_two_pow 9 ha))) ∨
      (∃ a : ℕ, 2 ≤ a ∧ Nonempty (G ≃* Multiplicative (ZMod (2 ^ (a - 1))) × DihedralGroup 3)) ∨
      (∃ a : ℕ, 4 ≤ a ∧ Nonempty (G ≃* C3SemidirectMod2 (a - 3))) ∨
      (∃ b : ℕ, 2 ≤ b ∧
        Nonempty (G ≃* Multiplicative (ZMod (3 ^ (b - 1))) × Multiplicative (ZMod 3))) ∨
      (∃ b : ℕ, 3 ≤ b ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 3 (b - 3))) ∨
      (∃ m : ℕ, 11 ≤ m ∧ Odd m ∧ Nonempty (G ≃* DihedralGroup m)) := Iff.rfl

private theorem inTable1_congr_imp {A B : Type*} [Group A] [Group B] (f : A ≃* B)
    (hA : InTable1 A) : InTable1 B := by
  rw [inTable1_iff] at hA ⊢
  rcases hA with ⟨a, b, ha, hb, ⟨g⟩⟩ | ⟨a, ha, ⟨g⟩⟩ | ⟨a, ha, ⟨g⟩⟩ | ⟨a, ha, ⟨g⟩⟩ |
    ⟨b, hb, ⟨g⟩⟩ | ⟨a, ha, ⟨g⟩⟩ | ⟨a, ha, ⟨g⟩⟩ | ⟨a, ha, ⟨g⟩⟩ | ⟨a, ha, ⟨g⟩⟩ |
    ⟨b, hb, ⟨g⟩⟩ | ⟨b, hb, ⟨g⟩⟩ | ⟨m, hm, hodd, ⟨g⟩⟩
  · exact Or.inl ⟨a, b, ha, hb, ⟨f.symm.trans g⟩⟩
  · exact Or.inr (Or.inl ⟨a, ha, ⟨f.symm.trans g⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨f.symm.trans g⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨f.symm.trans g⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, ⟨f.symm.trans g⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨f.symm.trans g⟩⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨f.symm.trans g⟩⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a, ha, ⟨f.symm.trans g⟩⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a, ha, ⟨f.symm.trans g⟩⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨b, hb, ⟨f.symm.trans g⟩⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨b, hb, ⟨f.symm.trans g⟩⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨m, hm, hodd, ⟨f.symm.trans g⟩⟩))))))))))

/-- `InTable1` is preserved under group isomorphism. -/
theorem InTable1.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    InTable1 G ↔ InTable1 H :=
  ⟨inTable1_congr_imp e, inTable1_congr_imp e.symm⟩

/-- A finite group $G$ belongs to one of the $13$ sporadic groups of Table 2
(`Largesum.tex:178-212`). -/
def InTable2 (G : Type*) [Group G] : Prop :=
  Nonempty (G ≃* QuaternionGroup 2) ∨
  Nonempty (G ≃* DihedralGroup 4) ∨
  Nonempty (G ≃* QuaternionGroup 4) ∨
  Nonempty (G ≃* ZModSemidirectQuaternion 3 2) ∨
  Nonempty (G ≃* SemidihedralGroup 0) ∨
  Nonempty (G ≃* DihedralGroup 10) ∨
  Nonempty (G ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∨
  Nonempty (G ≃* SplitMetacyclicGroup 15 4 (invUnit 15)
    (invUnit_pow_two_pow 15 (a := 2) (by omega))) ∨
  Nonempty (G ≃* DihedralGroup 8) ∨
  Nonempty (G ≃* SplitMetacyclicGroup 11 4 (invUnit 11)
    (invUnit_pow_two_pow 11 (a := 2) (by omega))) ∨
  Nonempty (G ≃* ZModSemidirectQuaternion 5 2) ∨
  Nonempty (G ≃* QuaternionGroup 8) ∨
  Nonempty (G ≃* DihedralGroup 12)

/-- Definitional unfolding for `InTable2`. -/
theorem inTable2_def (G : Type*) [Group G] :
    InTable2 G =
      (Nonempty (G ≃* QuaternionGroup 2) ∨
      Nonempty (G ≃* DihedralGroup 4) ∨
      Nonempty (G ≃* QuaternionGroup 4) ∨
      Nonempty (G ≃* ZModSemidirectQuaternion 3 2) ∨
      Nonempty (G ≃* SemidihedralGroup 0) ∨
      Nonempty (G ≃* DihedralGroup 10) ∨
      Nonempty (G ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∨
      Nonempty (G ≃* SplitMetacyclicGroup 15 4 (invUnit 15)
        (invUnit_pow_two_pow 15 (a := 2) (by omega))) ∨
      Nonempty (G ≃* DihedralGroup 8) ∨
      Nonempty (G ≃* SplitMetacyclicGroup 11 4 (invUnit 11)
        (invUnit_pow_two_pow 11 (a := 2) (by omega))) ∨
      Nonempty (G ≃* ZModSemidirectQuaternion 5 2) ∨
      Nonempty (G ≃* QuaternionGroup 8) ∨
      Nonempty (G ≃* DihedralGroup 12)) := by
  rw [InTable2]

/-- Characterization of `InTable2`. -/
theorem inTable2_iff (G : Type*) [Group G] :
    InTable2 G ↔
      Nonempty (G ≃* QuaternionGroup 2) ∨
      Nonempty (G ≃* DihedralGroup 4) ∨
      Nonempty (G ≃* QuaternionGroup 4) ∨
      Nonempty (G ≃* ZModSemidirectQuaternion 3 2) ∨
      Nonempty (G ≃* SemidihedralGroup 0) ∨
      Nonempty (G ≃* DihedralGroup 10) ∨
      Nonempty (G ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∨
      Nonempty (G ≃* SplitMetacyclicGroup 15 4 (invUnit 15)
        (invUnit_pow_two_pow 15 (a := 2) (by omega))) ∨
      Nonempty (G ≃* DihedralGroup 8) ∨
      Nonempty (G ≃* SplitMetacyclicGroup 11 4 (invUnit 11)
        (invUnit_pow_two_pow 11 (a := 2) (by omega))) ∨
      Nonempty (G ≃* ZModSemidirectQuaternion 5 2) ∨
      Nonempty (G ≃* QuaternionGroup 8) ∨
      Nonempty (G ≃* DihedralGroup 12) := Iff.rfl

private theorem inTable2_congr_imp {A B : Type*} [Group A] [Group B] (f : A ≃* B)
    (hA : InTable2 A) : InTable2 B := by
  rw [inTable2_iff] at hA ⊢
  rcases hA with h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨g⟩ := h; exact Or.inl ⟨f.symm.trans g⟩
  · obtain ⟨g⟩ := h; exact Or.inr (Or.inl ⟨f.symm.trans g⟩)
  · obtain ⟨g⟩ := h; exact Or.inr (Or.inr (Or.inl ⟨f.symm.trans g⟩))
  · obtain ⟨g⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f.symm.trans g⟩)))
  · obtain ⟨g⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f.symm.trans g⟩))))
  · obtain ⟨g⟩ := h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f.symm.trans g⟩)))))
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f.symm.trans g⟩))))))
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f.symm.trans g⟩)))))))
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨f.symm.trans g⟩))))))))
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨f.symm.trans g⟩)))))))))
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨f.symm.trans g⟩))))))))))
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨f.symm.trans g⟩)))))))))))
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨f.symm.trans g⟩)))))))))))

/-- `InTable2` is preserved under group isomorphism. -/
theorem InTable2.congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    InTable2 G ↔ InTable2 H :=
  ⟨inTable2_congr_imp e, inTable2_congr_imp e.symm⟩

/-- The value set $\Psi' = \{\psi'(G) : G \text{ finite}\} \subseteq \mathbb{R}$
(`Largesum.tex:92`). -/
def psiPrimeSet : Set ℝ :=
  {r : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G),
    (Group.normalizedElementOrderSum G : ℝ) = r}

/-- Definitional unfolding for `psiPrimeSet`. -/
theorem psiPrimeSet_def :
    psiPrimeSet = {r : ℝ | ∃ (G : Type) (_ : Group G) (_ : Finite G),
      (Group.normalizedElementOrderSum G : ℝ) = r} := by
  rw [psiPrimeSet]

/-- Membership characterization for `psiPrimeSet`. -/
@[simp] theorem mem_psiPrimeSet_iff (r : ℝ) :
    r ∈ psiPrimeSet ↔ ∃ (G : Type) (_ : Group G) (_ : Finite G),
      (Group.normalizedElementOrderSum G : ℝ) = r := Iff.rfl

/-- Every finite group in any universe `Type u` contributes its $\psi'$ value to `psiPrimeSet`. -/
theorem normalizedElementOrderSum_mem_psiPrimeSet {G : Type*} [Group G] [Finite G] :
    (Group.normalizedElementOrderSum G : ℝ) ∈ psiPrimeSet := by
  obtain ⟨G', _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  exact ⟨G', inferInstance, inferInstance, by rw [Group.normalizedElementOrderSum_congr e]⟩

end TablesAndPsiSet

end Papers.arxiv_2610_27846
