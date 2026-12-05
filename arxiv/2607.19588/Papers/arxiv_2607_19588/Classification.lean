module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On a function
   related to the Chermak-Delgado measure of a finite group", arXiv:2607.19588,
   https://arxiv.org/abs/2607.19588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19588.Defs
public import PaperLib.GroupTheory.Nilpotent.Supersolvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSix
import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import TauCeti.RepresentationTheory.CharacterTable.Solvable
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Commutativity, Supersolvability, and Solvability via the Chermak–Delgado Ratio

Formalizes Lemma 2.1 (`paper.tex:121-127`), small-group solvability bounds, the order-60
dichotomy, and Theorem 1.1 (`paper.tex:86-93`, proofs `paper.tex:146-175`) of Marius Tărnăuceanu,
*On a function related to the Chermak-Delgado measure of a finite group* (`arXiv:2607.19588`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_19588.isSupersolvable_iff_quotient_center`,
  `Papers.arxiv_2607_19588.isSupersolvable_of_isMulCommutative_of_index_eq_two`: Lemma 2.1.
- `Papers.arxiv_2607_19588.isSupersolvable_of_natCard_le_eight`,
  `Papers.arxiv_2607_19588.isSolvable_of_natCard_lt_sixty`,
  `Papers.arxiv_2607_19588.isCyclic_of_natCard_eq_fifteen`,
  `Papers.arxiv_2607_19588.exists_isCyclic_card_fifteen_of_not_isSimpleGroup`: auxiliary
  solvability and order-$60$ lemmas.
- `Papers.arxiv_2607_19588.isMulCommutative_of_one_fourth_lt_chermakDelgadoRatio`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_eq_one_fourth_iff`,
  `Papers.arxiv_2607_19588.isSupersolvable_of_one_ninth_lt_chermakDelgadoRatio`,
  `exists_selfCentralizing_index_three_of_chermakDelgadoRatio_eq_one_ninth`,
  `Papers.arxiv_2607_19588.isSolvable_of_one_sixtieth_lt_chermakDelgadoRatio`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_eq_one_sixtieth_iff`,
  `Papers.arxiv_2607_19588.theorem_1_1`: Theorem 1.1.

## Source correspondence

- Lemma 2.1 (`paper.tex:121-127`): `isSupersolvable_iff_quotient_center`,
  `isSupersolvable_of_isMulCommutative_of_index_eq_two`.
- Theorem 1.1 (`paper.tex:86-93`, proofs `paper.tex:146-175`):
  `isMulCommutative_of_one_fourth_lt_chermakDelgadoRatio`, `chermakDelgadoRatio_eq_one_fourth_iff`,
  `isSupersolvable_of_one_ninth_lt_chermakDelgadoRatio`,
  `exists_selfCentralizing_index_three_of_chermakDelgadoRatio_eq_one_ninth`,
  `isSolvable_of_one_sixtieth_lt_chermakDelgadoRatio`, `chermakDelgadoRatio_eq_one_sixtieth_iff`,
  `theorem_1_1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19588

private lemma isSupersolvable_of_prime_natCard {G : Type*} [Group G] [Finite G]
    (hp : (Nat.card G).Prime) : Group.IsSupersolvable G :=
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have : IsCyclic G := isCyclic_of_prime_card rfl; inferInstance

section Lemma21

private lemma isSupersolvable_of_zpowers_quotient {G : Type*} [Group G] (x : G)
    [(Subgroup.zpowers x).Normal] [Group.IsSupersolvable (G ⧸ Subgroup.zpowers x)] :
    Group.IsSupersolvable G :=
  have : IsCyclic (QuotientGroup.mk' (Subgroup.zpowers x)).ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' _)).isCyclic.mpr inferInstance
  Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' (Subgroup.zpowers x))

private lemma isSupersolvable_of_le_center_quotient :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G] (Z : Subgroup G)
      (hZ : Z ≤ Subgroup.center G), Nat.card Z = n →
      have : Z.Normal := Subgroup.normal_of_le_center hZ
      Group.IsSupersolvable (G ⧸ Z) → Group.IsSupersolvable G := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ Z hZ hcard _ hQ
    by_cases hn1 : n = 1
    · exact Group.IsSupersolvable.of_injective ((MonoidHom.ker_eq_bot_iff
        (QuotientGroup.mk' Z)).mp (by
          rw [QuotientGroup.ker_mk', Subgroup.card_eq_one.mp (hcard.trans hn1)]))
    · have hp := Nat.minFac_prime hn1; have : Fact n.minFac.Prime := ⟨hp⟩
      let : Fintype Z := Fintype.ofFinite Z
      obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card (G := Z) n.minFac
        (by rw [← Nat.card_eq_fintype_card, hcard]; exact Nat.minFac_dvd n)
      let N := Subgroup.zpowers (x : G); have hN_le : N ≤ Z := Subgroup.zpowers_le.mpr x.2
      have : N.Normal := Subgroup.normal_of_le_center (hN_le.trans hZ)
      let π := QuotientGroup.mk' N; let Z' := Z.map π
      have hZ'c : Z' ≤ Subgroup.center (G ⧸ N) := by
        rintro y ⟨z, hz, rfl⟩; refine Subgroup.mem_center_iff.mpr fun q ↦ ?_
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q; change π g * π z = π z * π g
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hZ hz) g]
      have : Z'.Normal := Subgroup.normal_of_le_center hZ'c
      have hQ' : Group.IsSupersolvable ((G ⧸ N) ⧸ Z') := (MulEquiv.isSupersolvable_iff
        (QuotientGroup.quotientQuotientEquivQuotient N Z hN_le)).mpr hQ
      let φ : Z →* Z' := (π.comp Z.subtype).codRestrict Z' fun z ↦ Subgroup.mem_map_of_mem π z.2
      have hZ'_lt : Nat.card Z' < n := by
        have hs : Function.Surjective φ := fun ⟨_, z, hz, rfl⟩ ↦ ⟨⟨z, hz⟩, rfl⟩
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hs).toEquiv,
          ← Subgroup.index_eq_card, ← hcard]
        have := φ.ker.card_mul_index; have : 0 < φ.ker.index := Subgroup.index_pos
        have := φ.ker.one_lt_card_iff_ne_bot.mpr fun h ↦ hp.ne_one <| by
          have hx := Subgroup.mem_bot.mp <| h ▸ (MonoidHom.mem_ker.trans Subtype.ext_iff).mpr
            ((QuotientGroup.eq_one_iff (x : G)).mpr (Subgroup.mem_zpowers (x : G)))
          rw [← hx_ord, hx, orderOf_one]
        nlinarith
      have := ih (Nat.card Z') hZ'_lt (G ⧸ N) Z' hZ'c rfl hQ'
      exact isSupersolvable_of_zpowers_quotient (x : G)

/-- A finite group $G$ is supersolvable if and only if $G / Z(G)$ is supersolvable. -/
theorem isSupersolvable_iff_quotient_center {G : Type*} [Group G] [Finite G] :
    Group.IsSupersolvable G ↔ Group.IsSupersolvable (G ⧸ Subgroup.center G) :=
  ⟨fun _ ↦ inferInstance, fun h ↦ isSupersolvable_of_le_center_quotient
    (Nat.card (Subgroup.center G)) G (Subgroup.center G) le_rfl rfl h⟩

private lemma isSupersolvable_of_isMulCommutative_of_index_eq_two_aux :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G], Nat.card G = n →
      ∀ (H : Subgroup G), IsMulCommutative H → H.index = 2 → Group.IsSupersolvable G := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hGcard H hH hidx
    by_cases hH_bot : H = ⊥
    · have hm := H.card_mul_index; rw [hidx, hH_bot, Subgroup.card_bot, one_mul] at hm
      exact isSupersolvable_of_prime_natCard (hm ▸ Nat.prime_two)
    · have hp := Nat.minFac_prime (H.one_lt_card_iff_ne_bot.mpr hH_bot).ne'
      have : Fact (Nat.card H).minFac.Prime := ⟨hp⟩; let : Fintype H := Fintype.ofFinite H
      obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card (G := H) (Nat.card H).minFac
        (by rw [← Nat.card_eq_fintype_card]; exact Nat.minFac_dvd _)
      let x : G := x₀.1; have hxH : x ∈ H := x₀.2
      have hx_ne : x ≠ 1 := fun h ↦ hp.ne_one
        (by rw [← hx₀, show x₀ = 1 from Subtype.ext h, orderOf_one])
      obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
        by_contra! hall; have := Subgroup.index_top (G := G)
        rw [← eq_top_iff.mpr fun a _ ↦ hall a] at this; omega
      have hg2 : g * g ∈ H := (Subgroup.mul_mem_iff_of_index_two hidx).mpr (iff_of_false hg hg)
      have hHc : ∀ {a b : G}, a ∈ H → b ∈ H → a * b = b * a := fun {a b} ha hb ↦
        congrArg Subtype.val (hH.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
      let y : G := g * x * g⁻¹
      have hyH : y ∈ H := (Subgroup.normal_of_index_eq_two hidx).conj_mem x hxH g
      obtain ⟨z, hzH, hz_ne, hgz⟩ :
          ∃ z : G, z ∈ H ∧ z ≠ 1 ∧ g * z * g⁻¹ ∈ Subgroup.zpowers z := by
        by_cases hxy1 : x * y = 1
        · refine ⟨x, hxH, hx_ne, ?_⟩; change y ∈ _
          rw [eq_inv_of_mul_eq_one_right hxy1]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers x)
        · have hy : g * y * g⁻¹ = x := by
            dsimp [y]; rw [show g * (g * x * g⁻¹) * g⁻¹ = (g * g) * x * (g * g)⁻¹ by group,
              hHc hg2 hxH]; group
          exact ⟨x * y, H.mul_mem hxH hyH, hxy1, by
            rw [show g * (x * y) * g⁻¹ = y * (g * y * g⁻¹) by dsimp [y]; group,
              hy, hHc hyH hxH]; exact Subgroup.mem_zpowers _⟩
      let N := Subgroup.zpowers z; have hNH : N ≤ H := Subgroup.zpowers_le.mpr hzH
      have : N.Normal := ⟨fun w hw k ↦ by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw; rw [← conj_zpow]
        refine Subgroup.zpow_mem N ?_ m
        by_cases hkH : k ∈ H
        · rw [hHc hkH hzH, mul_inv_cancel_right]; exact Subgroup.mem_zpowers z
        · have hk' : g⁻¹ * k ∈ H := (Subgroup.mul_mem_iff_of_index_two hidx).mpr
            (iff_of_false (fun h ↦ hg (H.inv_mem_iff.mp h)) hkH)
          rw [show k * z * k⁻¹ = g * ((g⁻¹ * k) * z * (g⁻¹ * k)⁻¹) * g⁻¹ by group,
            hHc hk' hzH, mul_inv_cancel_right]; exact hgz⟩
      let π := QuotientGroup.mk' N; let H' := H.map π
      have hH'c : IsMulCommutative H' := ⟨⟨fun ⟨_, a₀, ha₀, rfl⟩ ⟨_, b₀, hb₀, rfl⟩ ↦ Subtype.ext
        (by change π a₀ * π b₀ = π b₀ * π a₀; rw [← map_mul, ← map_mul, hHc ha₀ hb₀])⟩⟩
      have hH'i : H'.index = 2 := by
        rwa [← Subgroup.comap_map_eq_self (f := π) (H := H)
          (by rw [QuotientGroup.ker_mk']; exact hNH),
          Subgroup.index_comap_of_surjective H' (QuotientGroup.mk'_surjective N)] at hidx
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        rw [← N.index_eq_card]; have hm := N.card_mul_index; rw [hGcard] at hm
        have := N.one_lt_card_iff_ne_bot.mpr fun h ↦
          hz_ne (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers z))
        have : 0 < N.index := Subgroup.index_pos; nlinarith
      have := ih (Nat.card (G ⧸ N)) hQ_lt (G ⧸ N) rfl H' hH'c hH'i
      exact isSupersolvable_of_zpowers_quotient z

/-- A finite group having an abelian subgroup of index $2$ is supersolvable. -/
theorem isSupersolvable_of_isMulCommutative_of_index_eq_two {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [hH : IsMulCommutative H] (hidx : H.index = 2) :
    Group.IsSupersolvable G :=
  isSupersolvable_of_isMulCommutative_of_index_eq_two_aux (Nat.card G) G rfl H hH hidx

end Lemma21

section SmallGroups

private lemma sylow_card_eq_prime_of_mul {H : Type*} [Group H] [Finite H]
    (p k : ℕ) (hp : p.Prime) [Fact p.Prime] (hndvd : ¬ p ∣ k) (hcard : Nat.card H = p * k)
    (P : Sylow p H) : Nat.card P = p := by
  rw [P.card_eq_multiplicity]
  simpa using Equiv.Perm.pow_factorization_eq_of_dvd_of_not_dvd (k := 1) hp Nat.card_pos.ne'
    (by rw [hcard, pow_one]; exact ⟨k, rfl⟩) fun ⟨m, hm⟩ ↦ hndvd
      ⟨m, by rw [hcard, sq, mul_assoc] at hm; exact Nat.mul_left_cancel hp.pos hm⟩

private lemma card_sylow_dvd_of_card_eq_mul {H : Type*} [Group H] [Finite H]
    (p k : ℕ) (hp : p.Prime) [Fact p.Prime] (hndvd : ¬ p ∣ k) (hcard : Nat.card H = p * k) :
    Nat.card (Sylow p H) ∣ k := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p H))
  have hm := (P : Subgroup H).card_mul_index
  rw [sylow_card_eq_prime_of_mul p k hp hndvd hcard P, hcard] at hm
  rw [← Nat.mul_left_cancel hp.pos hm]; exact Equiv.Perm.card_sylow_dvd_index' P

private lemma unique_sylow_of_mul_lt {H : Type*} [Group H] [Finite H]
    (p k : ℕ) (hp : p.Prime) (hk0 : 0 < k) (hk : k < p) (h : Nat.card H = p * k) :
    Nat.card (Sylow p H) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd := card_sylow_dvd_of_card_eq_mul p k hp (Nat.not_dvd_of_pos_of_lt hk0 hk) h
  have hm := card_sylow_modEq_one p H
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ((Nat.le_of_dvd hk0 hd).trans_lt hk),
    Nat.mod_eq_of_lt hp.one_lt] at hm

private lemma isSupersolvable_of_pow_two {G : Type*} [Group G] [Finite G]
    {k : ℕ} (h : Nat.card G = 2 ^ k) : Group.IsSupersolvable G :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent G := (IsPGroup.of_card h).isNilpotent
  Group.IsSupersolvable.of_finite_of_isNilpotent

/-- Every finite group of order at most $8$ is supersolvable. -/
theorem isSupersolvable_of_natCard_le_eight {G : Type*} [Group G] [Finite G]
    (hle : Nat.card G ≤ 8) : Group.IsSupersolvable G := by
  have : 0 < Nat.card G := Nat.card_pos; interval_cases hn : Nat.card G
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hn).1; exact inferInstance
  · exact isSupersolvable_of_prime_natCard (hn ▸ Nat.prime_two)
  · exact isSupersolvable_of_prime_natCard (hn ▸ Nat.prime_three)
  · exact isSupersolvable_of_pow_two (k := 2) (by rw [hn]; norm_num)
  · exact isSupersolvable_of_prime_natCard (hn ▸ Nat.prime_five)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
    have hP := sylow_card_eq_prime_of_mul 3 2 Nat.prime_three (by decide) hn P
    have : Fact (Nat.card P).Prime := ⟨by rw [hP]; exact Nat.prime_three⟩
    have : IsCyclic P := isCyclic_of_prime_card rfl
    exact Group.IsSupersolvable.of_isCyclic_of_index_eq_two (M := (P : Subgroup G))
      (by have hm := (P : Subgroup G).card_mul_index; rw [hP, hn] at hm; omega)
  · exact isSupersolvable_of_prime_natCard (hn ▸ (by decide : Nat.Prime 7))
  · exact isSupersolvable_of_pow_two (k := 3) (by rw [hn]; norm_num)

private lemma exists_unique_sylow_of_natCard_eq_thirty {H : Type*} [Group H] [Finite H]
    (hcard : Nat.card H = 30) : Nat.card (Sylow 5 H) = 1 ∨ Nat.card (Sylow 3 H) = 1 := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP5 := sylow_card_eq_prime_of_mul (H := H) 5 6 Nat.prime_five (by decide) hcard
  have hP3 := sylow_card_eq_prime_of_mul (H := H) 3 10 Nat.prime_three (by decide) hcard
  by_contra! hcon; obtain ⟨hne5, hne3⟩ := hcon
  have hm5 : Nat.card (Sylow 5 H) % 5 = 1 := card_sylow_modEq_one 5 H
  have hm3 : Nat.card (Sylow 3 H) % 3 = 1 := card_sylow_modEq_one 3 H
  have := Nat.card_pos (α := Sylow 5 H); have := Nat.card_pos (α := Sylow 3 H)
  have hl5 := Nat.le_of_dvd (by decide)
    (card_sylow_dvd_of_card_eq_mul 5 6 Nat.prime_five (by decide) hcard)
  have hl3 := Nat.le_of_dvd (by decide)
    (card_sylow_dvd_of_card_eq_mul 3 10 Nat.prime_three (by decide) hcard)
  have hg5 := Equiv.Perm.card_sylow_mul_pred_le_card_orderOf_eq hP5
  have hg3 := Equiv.Perm.card_sylow_mul_pred_le_card_orderOf_eq hP3
  have hsum : (Finset.univ.filter fun x : H ↦ orderOf x = 5).card +
      (Finset.univ.filter fun x : H ↦ orderOf x = 3).card ≤ 30 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h5 h3 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h5 h3; omega)]
    exact (Finset.card_le_univ _).trans (by rw [← Nat.card_eq_fintype_card, hcard])
  omega

private lemma even_lt_sixty_cases {n : ℕ} (hpos : 0 < n) (hdvd2 : 2 ∣ n) (hlt : n < 60) :
    (∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ k * q ^ l) ∨ n = 30 ∨ n = 42 := by
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd2, hpos.ne'⟩
  by_cases hcard : (n.primeFactors.erase 2).card ≤ 1
  · left; have hprod := Nat.prod_primeFactors_pow_factorization hpos.ne'
    rcases Nat.eq_or_lt_of_le hcard with h1 | h0
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      have hqm : q ∈ n.primeFactors.erase 2 := by rw [hq]; simp
      refine ⟨2, q, n.factorization 2, n.factorization q, Nat.prime_two,
        Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqm), ?_⟩
      conv_lhs => rw [hprod, ← Finset.insert_erase h2m, hq,
        Finset.prod_pair (Finset.ne_of_mem_erase hqm).symm]
    · have hpf : n.primeFactors = {2} := by
        rw [← Finset.insert_erase h2m, Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)]; rfl
      refine ⟨2, 3, n.factorization 2, 0, Nat.prime_two, Nat.prime_three, ?_⟩
      rw [pow_zero, mul_one]; conv_lhs => rw [hprod, hpf, Finset.prod_singleton]
  · right; obtain ⟨p, hp_m, q, hq_m, hpq⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (n.primeFactors.erase 2).card)
    have hp2 := Finset.ne_of_mem_erase hp_m; have hq2 := Finset.ne_of_mem_erase hq_m
    have hp_f := Finset.mem_of_mem_erase hp_m; have hq_f := Finset.mem_of_mem_erase hq_m
    have hp_p := Nat.prime_of_mem_primeFactors hp_f
    have hq_p := Nat.prime_of_mem_primeFactors hq_f
    have h2pq : 2 * p * q ∣ n :=
      (((Nat.coprime_primes Nat.prime_two hq_p).mpr hq2.symm).mul_left
        ((Nat.coprime_primes hp_p hq_p).mpr hpq)).mul_dvd_of_dvd_of_dvd
        (((Nat.coprime_primes Nat.prime_two hp_p).mpr hp2.symm).mul_dvd_of_dvd_of_dvd
          hdvd2 (Nat.dvd_of_mem_primeFactors hp_f)) (Nat.dvd_of_mem_primeFactors hq_f)
    have hle := Nat.le_of_dvd hpos h2pq
    have : 3 ≤ p := by have := hp_p.two_le; omega
    have : 3 ≤ q := by have := hq_p.two_le; omega
    obtain ⟨hp9, hq9⟩ : p ≤ 9 ∧ q ≤ 9 := ⟨by nlinarith, by nlinarith⟩
    interval_cases p <;>
      first | exact absurd hp_p (by decide) | (interval_cases q <;>
        first | exact absurd hq_p (by decide) | exact absurd rfl hpq | omega)

private lemma isSolvable_of_unique_sylow_prime_mul {G : Type*} [Group G] [Finite G]
    (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hndvd : ¬ p ∣ q * r)
    (hcard : Nat.card G = p * (q * r)) (h1 : Nat.card (Sylow p G) = 1) :
    Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hP := sylow_card_eq_prime_of_mul p (q * r) hp hndvd hcard P
  have hQ : Nat.card (G ⧸ (P : Subgroup G)) = q * r := by
    rw [← Subgroup.index_eq_card]; have hm := (P : Subgroup G).card_mul_index
    rw [hP, hcard] at hm; exact Nat.mul_left_cancel hp.pos hm
  exact (Group.isSolvable_iff_subgroup_quotient (P : Subgroup G)).mpr
    ⟨Group.isSolvable_of_natCard_eq_prime_pow hp (k := 1) (by simpa using hP),
     Group.isSolvable_of_natCard_eq_prime_mul_prime hq hr hQ⟩

/-- Every finite group of order strictly less than $60$ is solvable. -/
theorem isSolvable_of_natCard_lt_sixty {G : Type*} [Group G] [Finite G]
    (hlt : Nat.card G < 60) : Group.IsSolvable G := by
  by_cases h2 : 2 ∣ Nat.card G
  · rcases even_lt_sixty_cases Nat.card_pos h2 hlt with ⟨p, q, k, l, hp, hq, hcard⟩ | h30 | h42
    · exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hq hcard
    · rcases exists_unique_sylow_of_natCard_eq_thirty h30 with h5 | h3
      · exact isSolvable_of_unique_sylow_prime_mul 5 2 3 Nat.prime_five Nat.prime_two
          Nat.prime_three (by decide) h30 h5
      · exact isSolvable_of_unique_sylow_prime_mul 3 2 5 Nat.prime_three Nat.prime_two
          Nat.prime_five (by decide) h30 h3
    · have hp7 : Nat.Prime 7 := by decide
      exact isSolvable_of_unique_sylow_prime_mul 7 2 3 hp7 Nat.prime_two Nat.prime_three
        (by decide) h42 (unique_sylow_of_mul_lt 7 6 hp7 (by omega) (by omega) h42)
  · exact Group.isSolvable_of_not_two_dvd_natCard_lt_sixty h2 hlt

/-- Every finite group of order $15$ is cyclic. -/
theorem isCyclic_of_natCard_eq_fifteen {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 15) : IsCyclic G := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h3 : Nat.card (Sylow 3 G) = 1 := by
    have hm : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    rcases Nat.prime_five.eq_one_or_self_of_dvd _ (card_sylow_dvd_of_card_eq_mul 3 5
      Nat.prime_three (by decide) hcard) with h | h <;> omega
  have h5 := unique_sylow_of_mul_lt (H := G) 5 3 Nat.prime_five (by omega) (by omega) (by omega)
  have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h3).1
  have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp h5).1
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 5 G))
  have hPn := P.normal_of_subsingleton; have hQn := Q.normal_of_subsingleton
  have hPc := sylow_card_eq_prime_of_mul 3 5 Nat.prime_three (by decide) hcard P
  have hQc := sylow_card_eq_prime_of_mul 5 3 Nat.prime_five (by decide) (by omega) Q
  let : Fintype P := Fintype.ofFinite P; let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card (G := P) 3
    (by rw [← Nat.card_eq_fintype_card, hPc])
  obtain ⟨y₀, hy₀⟩ := exists_prime_orderOf_dvd_card (G := Q) 5
    (by rw [← Nat.card_eq_fintype_card, hQc])
  have hx_ord : orderOf (x₀ : G) = 3 :=
    (orderOf_injective _ (P : Subgroup G).subtype_injective x₀).trans hx₀
  have hy_ord : orderOf (y₀ : G) = 5 :=
    (orderOf_injective _ (Q : Subgroup G).subtype_injective y₀).trans hy₀
  have hcomm : Commute (x₀ : G) (y₀ : G) := by
    let c : G := (x₀ : G) * y₀ * (x₀ : G)⁻¹ * (y₀ : G)⁻¹
    have hd1 := hPc ▸ Subgroup.orderOf_dvd_natCard (s := (P : Subgroup G))
      ((show (x₀ : G) * (y₀ * (x₀ : G)⁻¹ * (y₀ : G)⁻¹) = c by dsimp [c]; group) ▸
        (P : Subgroup G).mul_mem x₀.2 (hPn.conj_mem _ ((P : Subgroup G).inv_mem x₀.2) y₀))
    have hd2 := hQc ▸ Subgroup.orderOf_dvd_natCard (s := (Q : Subgroup G))
      ((Q : Subgroup G).mul_mem (hQn.conj_mem _ y₀.2 x₀) ((Q : Subgroup G).inv_mem y₀.2))
    have hc1 : c = 1 := orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
      (by decide : Nat.Coprime 3 5).gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
    exact mul_inv_eq_one.mp (by rw [show (x₀ : G) * y₀ * ((y₀ : G) * x₀)⁻¹ = c by
      dsimp [c]; group, hc1])
  exact isCyclic_of_orderOf_eq_card ((x₀ : G) * y₀) <| by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx_ord, hy_ord]; decide),
      hx_ord, hy_ord, hcard]

open scoped Pointwise in
private lemma exists_card_fifteen_of_normal_three_or_five {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 60) {K : Subgroup G} (hK_norm : K.Normal)
    (hK_card : Nat.card K = 3 ∨ Nat.card K = 5) : ∃ C : Subgroup G, Nat.card C = 15 := by
  have join_card : ∀ (p q k : ℕ) [Fact p.Prime], ¬ p ∣ k → 60 = p * k → Nat.card K = q →
      Nat.Coprime q p → q * p = 15 →
      Nat.card ↥(K ⊔ (Classical.arbitrary (Sylow p G) : Subgroup G)) = 15 :=
    fun p q k _ hndvd hk hKq hcop h15 ↦ by
      set P : Sylow p G := Classical.arbitrary (Sylow p G)
      have hPp := sylow_card_eq_prime_of_mul p k Fact.out hndvd (hcard.trans hk) P
      have hd1 := Subgroup.card_dvd_of_le (H := K ⊓ (P : Subgroup G)) inf_le_left
      have hd2 := Subgroup.card_dvd_of_le (H := K ⊓ (P : Subgroup G)) inf_le_right
      rw [hKq] at hd1; rw [hPp] at hd2
      have hinf : Nat.card ↥(K ⊓ (P : Subgroup G)) = 1 :=
        Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
      have hm := Subgroup.ncard_mul_mul_card_inf K (P : Subgroup G)
      rwa [← Subgroup.normal_mul (N := K) (H := (P : Subgroup G)), ← Nat.card_coe_set_eq,
        hinf, mul_one, hKq, hPp, h15] at hm
  rcases hK_card with h3 | h5
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact ⟨_, join_card 5 3 12 (by decide) rfl h3 (by decide) rfl⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ⟨_, join_card 3 5 20 (by decide) rfl h5 (by decide) rfl⟩

private lemma exists_normal_prime_of_normal_sylow {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (p k : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ k)
    (hN : Nat.card N = p * k) (h1 : Nat.card (Sylow p N) = 1) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Subsingleton (Sylow p N) := (Nat.card_eq_one_iff_unique.mp h1).1
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p N))
  have : (P : Subgroup N).Characteristic := inferInstance
  refine ⟨(P : Subgroup N).map N.subtype, inferInstance, ?_⟩
  rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ N.subtype_injective).symm.toEquiv]
  exact sylow_card_eq_prime_of_mul p k hp hndvd hN P

private lemma normal_comap_sylow_of_quotient {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 60) {N : Subgroup G} (hN : N.Normal) (p k : ℕ) (hp : p.Prime)
    (hndvd : ¬ p ∣ k) (hQ : Nat.card (G ⧸ N) = p * k) (h1 : Nat.card (Sylow p (G ⧸ N)) = 1) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = Nat.card N * p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Subsingleton (Sylow p (G ⧸ N)) := (Nat.card_eq_one_iff_unique.mp h1).1
  obtain ⟨Pbar⟩ := (inferInstance : Nonempty (Sylow p (G ⧸ N)))
  have hPc := sylow_card_eq_prime_of_mul p k hp hndvd hQ Pbar
  let π := QuotientGroup.mk' N; let H := (Pbar : Subgroup (G ⧸ N)).comap π
  refine ⟨H, Pbar.normal_of_subsingleton.comap π, ?_⟩
  have h1' := H.card_mul_index; have h2' := (Pbar : Subgroup (G ⧸ N)).card_mul_index
  have hN' := N.card_mul_index; rw [N.index_eq_card, hQ, hcard] at hN'; rw [hPc, hQ] at h2'
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N),
    Nat.mul_left_cancel hp.pos h2', hcard] at h1'
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hQ; exact Nat.card_pos.ne' hQ
  exact Nat.mul_right_cancel hk0 (by nlinarith)

private lemma exists_normal_three_or_five_of_normal_card_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 60) {N : Subgroup G} (hN : N.Normal) (h4 : Nat.card N = 4) :
    ∃ K : Subgroup G, K.Normal ∧ (Nat.card K = 3 ∨ Nat.card K = 5) := by
  have hQ : Nat.card (G ⧸ N) = 15 := by
    rw [← Subgroup.index_eq_card]; have hm := N.card_mul_index; rw [h4, hcard] at hm; omega
  obtain ⟨H, _, hHc⟩ := normal_comap_sylow_of_quotient hcard hN 5 3 Nat.prime_five
    (by decide) hQ (unique_sylow_of_mul_lt 5 3 Nat.prime_five (by omega) (by omega) hQ)
  rw [h4] at hHc
  obtain ⟨K, hKn, hKc⟩ := exists_normal_prime_of_normal_sylow 5 4 Nat.prime_five
    (by decide) hHc (unique_sylow_of_mul_lt 5 4 Nat.prime_five (by omega) (by omega) hHc)
  exact ⟨K, hKn, Or.inr hKc⟩

private lemma exists_normal_three_or_five_of_normal_card_twelve {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 60) {N : Subgroup G} (hN : N.Normal) (h12 : Nat.card N = 12) :
    ∃ K : Subgroup G, K.Normal ∧ (Nat.card K = 3 ∨ Nat.card K = 5) := by
  classical
  let : Fintype N := Fintype.ofFinite N
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP3 := sylow_card_eq_prime_of_mul (H := N) 3 4 Nat.prime_three (by decide) h12
  have hP2 : ∀ P : Sylow 2 N, Nat.card P = 4 := fun P ↦ by
    rw [P.card_eq_multiplicity]; exact Equiv.Perm.pow_factorization_eq_of_dvd_of_not_dvd (k := 2)
      Nat.prime_two Nat.card_pos.ne' (by rw [h12]; decide) (by rw [h12]; decide)
  have hn3m : Nat.card (Sylow 3 N) % 3 = 1 := card_sylow_modEq_one 3 N
  have := Nat.card_pos (α := Sylow 3 N)
  have hn3l := Nat.le_of_dvd (by decide)
    (card_sylow_dvd_of_card_eq_mul 3 4 Nat.prime_three (by decide) h12)
  by_cases hn3_1 : Nat.card (Sylow 3 N) = 1
  · obtain ⟨K, hKn, hKc⟩ := exists_normal_prime_of_normal_sylow 3 4 Nat.prime_three
      (by decide) h12 hn3_1; exact ⟨K, hKn, Or.inl hKc⟩
  · have hn3_4 : Nat.card (Sylow 3 N) = 4 := by omega
    have hn2_1 : Nat.card (Sylow 2 N) = 1 := by
      by_contra hne1; have := Nat.card_pos (α := Sylow 2 N)
      have hgt1 : 1 < Fintype.card (Sylow 2 N) := by rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨Q₁, Q₂, hQne⟩ := Fintype.one_lt_card_iff.mp hgt1
      have hnot_le : ¬ (Q₂ : Subgroup N) ≤ (Q₁ : Subgroup N) := fun hle ↦
        hQne (Sylow.ext (Subgroup.eq_of_le_of_card_ge hle (by rw [hP2 Q₁, hP2 Q₂])).symm)
      obtain ⟨y, hy2, hy1⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      let F1 : Finset N := Finset.univ.filter (· ∈ (Q₁ : Subgroup N))
      have hSc : (insert y F1).card = 5 := by
        rw [Finset.card_insert_of_notMem fun h ↦ hy1 (Finset.mem_filter.mp h).2,
          ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hP2 Q₁]
      have hS3 := Equiv.Perm.card_sylow_mul_pred_le_card_orderOf_eq hP3
      have hsum : (insert y F1).card +
          (Finset.univ.filter fun x : N ↦ orderOf x = 3).card ≤ 12 := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxS hx3 ↦ by
          rcases Finset.mem_insert.mp hxS with rfl | hx1
          · exact absurd ((Finset.mem_filter.mp hx3).2 ▸ hP2 Q₂ ▸
              Subgroup.orderOf_dvd_natCard (s := (Q₂ : Subgroup N)) hy2) (by decide)
          · exact absurd ((Finset.mem_filter.mp hx3).2 ▸ hP2 Q₁ ▸ Subgroup.orderOf_dvd_natCard
              (s := (Q₁ : Subgroup N)) (Finset.mem_filter.mp hx1).2) (by decide))]
        exact (Finset.card_le_univ _).trans (by rw [← Nat.card_eq_fintype_card, h12])
      omega
    have : Subsingleton (Sylow 2 N) := (Nat.card_eq_one_iff_unique.mp hn2_1).1
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 N))
    have : (Q : Subgroup N).Characteristic := inferInstance
    exact exists_normal_three_or_five_of_normal_card_four hcard inferInstance (by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ N.subtype_injective).symm.toEquiv,
        hP2 Q])

/-- Every non-simple finite group of order $60$ contains a cyclic subgroup of order $15$. -/
theorem exists_isCyclic_card_fifteen_of_not_isSimpleGroup {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 60) (hnsimp : ¬ IsSimpleGroup G) :
    ∃ C : Subgroup G, IsCyclic C ∧ Nat.card C = 15 := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨N, hNn, hNb, hNt⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra! hall; exact hnsimp ⟨fun H hH ↦ or_iff_not_imp_left.mpr (hall H hH)⟩
  have hN1 : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hNb
  have hN60 : Nat.card N < 60 := by
    have hm := N.card_mul_index; rw [hcard] at hm
    have := N.one_lt_index_of_ne_top hNt; nlinarith [Nat.card_pos (α := N)]
  have hNd : Nat.card N ∣ 60 := hcard ▸ Subgroup.card_subgroup_dvd_card N
  suffices h15 : ∃ C : Subgroup G, Nat.card C = 15 by
    obtain ⟨C, hC⟩ := h15; exact ⟨C, isCyclic_of_natCard_eq_fifteen hC, hC⟩
  have h35 : (∃ K : Subgroup G, K.Normal ∧ (Nat.card K = 3 ∨ Nat.card K = 5)) →
      ∃ C : Subgroup G, Nat.card C = 15 := fun ⟨K, hKn, hKc⟩ ↦
    exists_card_fifteen_of_normal_three_or_five hcard hKn hKc
  have norm_lt : ∀ {M : Subgroup G} (p k : ℕ), M.Normal → p.Prime → 0 < k → k < p →
      (p = 3 ∨ p = 5) → Nat.card M = p * k → ∃ C : Subgroup G, Nat.card C = 15 :=
    fun {M} p k _ hp hk0 hk hp35 hM ↦ by
      obtain ⟨K, hK, hKp⟩ := exists_normal_prime_of_normal_sylow p k hp
        (Nat.not_dvd_of_pos_of_lt hk0 hk) hM (unique_sylow_of_mul_lt p k hp hk0 hk hM)
      exact h35 ⟨K, hK, by rcases hp35 with rfl | rfl <;> [left; right] <;> exact hKp⟩
  interval_cases hNc : Nat.card N <;> try (norm_num at hNd; done)
  · have hQ30 : Nat.card (G ⧸ N) = 30 := by
      rw [← Subgroup.index_eq_card]; have hm := N.card_mul_index; rw [hNc, hcard] at hm; omega
    rcases exists_unique_sylow_of_natCard_eq_thirty hQ30 with h5 | h3
    · obtain ⟨H, hHn, _⟩ := normal_comap_sylow_of_quotient hcard hNn 5 6 Nat.prime_five
        (by decide) hQ30 h5
      exact norm_lt 5 2 hHn Nat.prime_five (by omega) (by omega) (Or.inr rfl) (by omega)
    · obtain ⟨H, hHn, _⟩ := normal_comap_sylow_of_quotient hcard hNn 3 10 Nat.prime_three
        (by decide) hQ30 h3
      exact norm_lt 3 2 hHn Nat.prime_three (by omega) (by omega) (Or.inl rfl) (by omega)
  · exact h35 ⟨N, hNn, Or.inl hNc⟩
  · exact h35 (exists_normal_three_or_five_of_normal_card_four hcard hNn hNc)
  · exact h35 ⟨N, hNn, Or.inr hNc⟩
  · exact norm_lt 3 2 hNn Nat.prime_three (by omega) (by omega) (Or.inl rfl) hNc
  · exact norm_lt 5 2 hNn Nat.prime_five (by omega) (by omega) (Or.inr rfl) hNc
  · exact h35 (exists_normal_three_or_five_of_normal_card_twelve hcard hNn hNc)
  · exact ⟨N, hNc⟩
  · exact norm_lt 5 4 hNn Nat.prime_five (by omega) (by omega) (Or.inr rfl) hNc
  · apply h35; rcases exists_unique_sylow_of_natCard_eq_thirty hNc with h5 | h3
    · obtain ⟨K, hK, hK5⟩ := exists_normal_prime_of_normal_sylow 5 6 Nat.prime_five
        (by decide) hNc h5; exact ⟨K, hK, Or.inr hK5⟩
    · obtain ⟨K, hK, hK3⟩ := exists_normal_prime_of_normal_sylow 3 10 Nat.prime_three
        (by decide) hNc h3; exact ⟨K, hK, Or.inl hK3⟩

end SmallGroups

section Theorem11

private lemma chermakDelgadoMin_eq_center_of_max_eq_top {G : Type*} [Group G] [Finite G]
    (hmax : Group.chermakDelgadoMax G = ⊤) : Group.chermakDelgadoMin G = Subgroup.center G := by
  rw [Group.chermakDelgadoMin_eq_centralizer_max, hmax, Subgroup.coe_top,
    Subgroup.centralizer_univ]

private lemma nontrivial_of_not_isMulCommutative {G : Type*} [Group G]
    (hnc : ¬ IsMulCommutative G) : Nontrivial G := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hnc inferInstance

private lemma index_min_mul_index_max_lt {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : 0 < k)
    (hgt : (1 : ℚ) / (k : ℚ) < chermakDelgadoRatio G) :
    (Group.chermakDelgadoMin G).index * (Group.chermakDelgadoMax G).index < k := by
  rw [chermakDelgadoRatio_eq_inv_index_min_mul_index_max, one_div, one_div] at hgt
  have hL : (0 : ℚ) < (Group.chermakDelgadoMin G).index := by exact_mod_cast Subgroup.index_pos
  have hM : (0 : ℚ) < (Group.chermakDelgadoMax G).index := by exact_mod_cast Subgroup.index_pos
  exact_mod_cast (inv_lt_inv₀ (by exact_mod_cast hk) (mul_pos hL hM)).mp hgt

private lemma index_min_mul_index_max_eq {G : Type*} [Group G] [Finite G] {k : ℕ}
    (heq : chermakDelgadoRatio G = 1 / (k : ℚ)) :
    (Group.chermakDelgadoMin G).index * (Group.chermakDelgadoMax G).index = k := by
  rw [chermakDelgadoRatio_eq_inv_index_min_mul_index_max, one_div, one_div, inv_inj] at heq
  exact_mod_cast heq

/-- If $f(G) > \frac{1}{4}$, then $G$ is abelian. -/
theorem isMulCommutative_of_one_fourth_lt_chermakDelgadoRatio {G : Type*} [Group G] [Finite G]
    (hgt : (1 : ℚ) / 4 < chermakDelgadoRatio G) : IsMulCommutative G := by
  by_contra hnc; have := nontrivial_of_not_isMulCommutative hnc
  have hp := (Nat.minFac_prime (Finite.one_lt_card (α := G)).ne').two_le
  have := one_div_le_one_div_of_le (a := (4 : ℚ)) (b := ((Nat.card G).minFac : ℚ) ^ 2)
    (by norm_num) (by nlinarith [show (2 : ℚ) ≤ (Nat.card G).minFac from by exact_mod_cast hp])
  linarith [chermakDelgadoRatio_le_inv_minFac_sq hnc]

/-- $f(G) = \frac{1}{4}$ if and only if $G$ has a self-centralizing subgroup of index $2$. -/
theorem chermakDelgadoRatio_eq_one_fourth_iff {G : Type*} [Group G] [Finite G] :
    chermakDelgadoRatio G = 1 / 4 ↔
      ∃ H : Subgroup G, H.index = 2 ∧ Subgroup.centralizer (H : Set G) = H := by
  constructor
  · intro heq
    have hnc : ¬ IsMulCommutative G := fun hc ↦ by
      linarith [(chermakDelgadoRatio_eq_one_iff G).mpr hc]
    have := nontrivial_of_not_isMulCommutative hnc
    have hp := Nat.minFac_prime (Finite.one_lt_card (α := G)).ne'
    have hle := chermakDelgadoRatio_le_inv_minFac_sq hnc; rw [heq] at hle
    have hsq : ((Nat.card G).minFac : ℚ) ^ 2 ≤ 4 :=
      (one_div_le_one_div (by norm_num) (sq_pos_of_pos (by exact_mod_cast hp.pos))).mp hle
    have hmin : (Nat.card G).minFac = 2 := le_antisymm
      (by nlinarith [show (Nat.card G).minFac ^ 2 ≤ 4 from by exact_mod_cast hsq]) hp.two_le
    exact hmin ▸ (chermakDelgadoRatio_eq_inv_minFac_sq_iff hnc).mp (by rw [heq, hmin]; norm_num)
  · rintro ⟨H, hH_idx, hH_cent⟩
    have : IsMulCommutative H := ⟨⟨fun x y ↦ Subtype.ext (hH_cent.ge x.2 y y.2).symm⟩⟩
    refine le_antisymm ?_ (by simpa [hH_idx, show (2 : ℚ) ^ 2 = 4 by norm_num] using
      inv_index_sq_le_chermakDelgadoRatio_of_isMulCommutative H)
    by_contra! hgt
    rw [Subgroup.centralizer_eq_top_iff_subset.mpr fun x _ ↦ Subgroup.mem_center_iff.mpr
      fun g ↦ (isMulCommutative_of_one_fourth_lt_chermakDelgadoRatio hgt).is_comm.comm g x]
      at hH_cent
    rw [← hH_cent, Subgroup.index_top] at hH_idx; omega

/-- If $f(G) > \frac{1}{9}$, then $G$ is supersolvable. -/
theorem isSupersolvable_of_one_ninth_lt_chermakDelgadoRatio {G : Type*} [Group G] [Finite G]
    (hgt : (1 : ℚ) / 9 < chermakDelgadoRatio G) : Group.IsSupersolvable G := by
  set L := Group.chermakDelgadoMin G; set M := Group.chermakDelgadoMax G
  have hprod_lt : L.index * M.index < 9 :=
    index_min_mul_index_max_lt (k := 9) (by decide) (by simpa using hgt)
  have hLp : 0 < L.index := Subgroup.index_pos; have hMp : 0 < M.index := Subgroup.index_pos
  have hML : M.index ≤ L.index :=
    Nat.le_of_dvd hLp (chermakDelgadoMax_index_dvd_chermakDelgadoMin_index G)
  have hMc : M.index = 1 ∨ M.index = 2 := by have : M.index < 3 := (by nlinarith); omega
  rcases hMc with hM1 | hM2
  · have hLe : L = Subgroup.center G :=
      chermakDelgadoMin_eq_center_of_max_eq_top (Subgroup.index_eq_one.mp hM1)
    have : Group.IsSupersolvable (G ⧸ Subgroup.center G) := isSupersolvable_of_natCard_le_eight
      (by rw [← Subgroup.index_eq_card, ← hLe]; rw [hM1, mul_one] at hprod_lt; omega)
    exact isSupersolvable_iff_quotient_center.mpr this
  · have hGe := chermakDelgadoRatio_eq_chermakDelgadoMax_div_index_sq G
    rw [show Group.chermakDelgadoMax G = M from rfl, hM2] at hGe
    have := isMulCommutative_of_one_fourth_lt_chermakDelgadoRatio (G := M) (by linarith)
    exact isSupersolvable_of_isMulCommutative_of_index_eq_two hM2

/-- If $f(G) = \frac{1}{9}$, then $G$ has a self-centralizing subgroup of index $3$. -/
theorem exists_selfCentralizing_index_three_of_chermakDelgadoRatio_eq_one_ninth
    {G : Type*} [Group G] [Finite G] (heq : chermakDelgadoRatio G = 1 / 9) :
    ∃ H : Subgroup G, H.index = 3 ∧ Subgroup.centralizer (H : Set G) = H := by
  have hnc : ¬ IsMulCommutative G := fun hc ↦ by
    linarith [(chermakDelgadoRatio_eq_one_iff G).mpr hc]
  set L := Group.chermakDelgadoMin G; set M := Group.chermakDelgadoMax G
  have hLp : 0 < L.index := Subgroup.index_pos; have hMp : 0 < M.index := Subgroup.index_pos
  have hprod : L.index * M.index = 9 :=
    index_min_mul_index_max_eq (k := 9) (by simpa using heq)
  by_cases hM : M = ⊤
  · have hQ : Nat.card (G ⧸ Subgroup.center G) = 9 := by
      rw [← Subgroup.index_eq_card, ← chermakDelgadoMin_eq_center_of_max_eq_top hM]
      rw [hM, Subgroup.index_top, mul_one] at hprod; exact hprod
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
    obtain ⟨xbar, hxbar⟩ := exists_prime_orderOf_dvd_card (G := G ⧸ Subgroup.center G) 3
      (by rw [← Nat.card_eq_fintype_card, hQ]; decide)
    let C := Subgroup.zpowers xbar
    have hHi : (C.comap (QuotientGroup.mk' (Subgroup.center G))).index = 3 := by
      rw [Subgroup.index_comap_of_surjective C (QuotientGroup.mk'_surjective _)]
      have hm := C.card_mul_index; rw [Nat.card_zpowers, hxbar, hQ] at hm; omega
    have : IsMulCommutative (C.comap (QuotientGroup.mk' (Subgroup.center G))) :=
      isMulCommutative_comap_of_isCyclic le_rfl C
    exact ⟨_, hHi, centralizer_eq_self_of_isMulCommutative_of_prime_index
      (hHi ▸ Nat.prime_three) hnc⟩
  · have hM_ne : M.index ≠ 1 := fun h1 ↦ hM (Subgroup.index_eq_one.mp h1)
    have hML : M.index ≤ L.index :=
      Nat.le_of_dvd hLp (chermakDelgadoMax_index_dvd_chermakDelgadoMin_index G)
    have hM_eq : M.index = 3 := by
      obtain ⟨hM1, hM3⟩ : 1 < M.index ∧ M.index ≤ 3 := ⟨by omega, by nlinarith⟩
      interval_cases M.index <;> omega
    have hL_eq : L.index = 3 := by nlinarith
    have hLM : L = M := Subgroup.eq_of_le_of_card_ge
      (Group.chermakDelgadoMin_le_chermakDelgadoMax G) (by
        have h1 := L.card_mul_index; have h2 := M.card_mul_index
        rw [hL_eq] at h1; rw [hM_eq] at h2; omega)
    refine ⟨M, hM_eq, ?_⟩; conv_rhs => rw [← hLM]
    exact (Group.chermakDelgadoMin_eq_centralizer_max G).symm

private lemma isSolvable_of_one_sixtieth_lt_chermakDelgadoRatio_aux :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G], Nat.card G = n →
      (1 : ℚ) / 60 < chermakDelgadoRatio G → Group.IsSolvable G := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hcard hgt
    set L := Group.chermakDelgadoMin G; set M := Group.chermakDelgadoMax G
    have hprod : L.index * M.index < 60 :=
      index_min_mul_index_max_lt (k := 60) (by decide) (by simpa using hgt)
    have hMp : 0 < M.index := Subgroup.index_pos
    by_cases hM : M = ⊤
    · have hQ : Nat.card (G ⧸ Subgroup.center G) < 60 := by
        rw [← Subgroup.index_eq_card, ← chermakDelgadoMin_eq_center_of_max_eq_top hM]
        rw [hM, Subgroup.index_top, mul_one] at hprod; exact hprod
      exact (Group.isSolvable_iff_subgroup_quotient _).mpr
        ⟨inferInstance, isSolvable_of_natCard_lt_sixty hQ⟩
    · have hM_ne : M.index ≠ 1 := fun h1 ↦ hM (Subgroup.index_eq_one.mp h1)
      have hm := M.card_mul_index; rw [hcard] at hm
      have hM_lt : Nat.card M < n := (lt_mul_of_one_lt_right Nat.card_pos (by omega)).trans_eq hm
      have hMr : (1 : ℚ) / 60 < chermakDelgadoRatio M := by
        have hGe := chermakDelgadoRatio_eq_chermakDelgadoMax_div_index_sq G
        rw [show Group.chermakDelgadoMax G = M from rfl] at hGe
        have h1 : (1 : ℚ) ≤ (M.index : ℚ) := by exact_mod_cast hMp
        have := div_le_self (chermakDelgadoRatio_pos M).le
          (by nlinarith : (1 : ℚ) ≤ (M.index : ℚ) ^ 2); linarith
      exact (Group.isSolvable_iff_subgroup_quotient M).mpr ⟨ih (Nat.card M) hM_lt M rfl hMr,
        isSolvable_of_natCard_lt_sixty
          (by rw [← Subgroup.index_eq_card]; nlinarith [Subgroup.index_pos (H := L)])⟩

/-- If $f(G) > \frac{1}{60}$, then $G$ is solvable. -/
theorem isSolvable_of_one_sixtieth_lt_chermakDelgadoRatio {G : Type*} [Group G] [Finite G]
    (hgt : (1 : ℚ) / 60 < chermakDelgadoRatio G) : Group.IsSolvable G :=
  isSolvable_of_one_sixtieth_lt_chermakDelgadoRatio_aux (Nat.card G) G rfl hgt

/-- $f(G) = \frac{1}{60}$ if and only if $G / Z(G) \cong A_5$. -/
theorem chermakDelgadoRatio_eq_one_sixtieth_iff {G : Type*} [Group G] [Finite G] :
    chermakDelgadoRatio G = 1 / 60 ↔
      Nonempty ((G ⧸ Subgroup.center G) ≃* alternatingGroup (Fin 5)) := by
  constructor
  · intro heq
    set L := Group.chermakDelgadoMin G; set M := Group.chermakDelgadoMax G
    have : 0 < L.index := Subgroup.index_pos; have : 0 < M.index := Subgroup.index_pos
    have hprod : L.index * M.index = 60 :=
      index_min_mul_index_max_eq (k := 60) (by simpa using heq)
    have hsq : M.index ^ 2 ∣ 60 := by
      obtain ⟨k, hk⟩ := chermakDelgadoMax_index_dvd_chermakDelgadoMin_index G
      exact ⟨k, by rw [hk] at hprod; linarith [sq M.index]⟩
    have : M.index ≤ 7 := by nlinarith [Nat.le_of_dvd (by decide) hsq]
    have hM_cases : M.index = 1 ∨ M.index = 2 := by
      interval_cases h : M.index <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hsq
    rcases hM_cases with hM1 | hM2
    · have hQ : Nat.card (G ⧸ Subgroup.center G) = 60 := by
        rw [← Subgroup.index_eq_card, ← chermakDelgadoMin_eq_center_of_max_eq_top
          (Subgroup.index_eq_one.mp hM1)]; rw [hM1, mul_one] at hprod; exact hprod
      by_contra hnot
      obtain ⟨C, _, hCc⟩ := exists_isCyclic_card_fifteen_of_not_isSimpleGroup hQ fun _ ↦
        hnot (Equiv.Perm.mulEquiv_alternatingGroup_fin_five_of_simple_card_60 hQ)
      let H := C.comap (QuotientGroup.mk' (Subgroup.center G))
      have : IsMulCommutative H := isMulCommutative_comap_of_isCyclic le_rfl C
      have hHi : H.index = 4 := by
        rw [Subgroup.index_comap_of_surjective C (QuotientGroup.mk'_surjective _)]
        have hm := C.card_mul_index; rw [hCc, hQ] at hm; omega
      have hrl := inv_index_sq_le_chermakDelgadoRatio_of_isMulCommutative H
      rw [hHi, heq] at hrl; norm_num at hrl
    · exfalso
      have hMr : chermakDelgadoRatio M = 1 / 15 := by
        have hGe := chermakDelgadoRatio_eq_chermakDelgadoMax_div_index_sq G
        rw [show Group.chermakDelgadoMax G = M from rfl, hM2, heq] at hGe; linarith
      have hMtop : Group.chermakDelgadoMax M = ⊤ := top_le_iff.mp <| Group.le_chermakDelgadoMax <|
        by rw [← Subgroup.isChermakDelgado_map_subtype_chermakDelgadoMax_iff,
            ← MonoidHom.range_eq_map, Subgroup.range_subtype]
           exact Group.isChermakDelgado_chermakDelgadoMax G
      have hMe := chermakDelgadoRatio_eq_inv_index_min_mul_index_max M
      rw [hMr, chermakDelgadoMin_eq_center_of_max_eq_top hMtop, hMtop, Subgroup.index_top] at hMe
      simp only [Nat.cast_one, mul_one, one_div, inv_inj] at hMe
      have : IsCyclic (M ⧸ Subgroup.center M) := isCyclic_of_natCard_eq_fifteen
        (by rw [← Subgroup.index_eq_card]; exact_mod_cast hMe.symm)
      have : IsMulCommutative M := isMulCommutative_of_isCyclic_quotient_le_center le_rfl
      linarith [(chermakDelgadoRatio_eq_one_iff M).mpr this]
  · rintro ⟨e⟩
    have hidx : (Subgroup.center G).index = 60 := by
      rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, alternatingGroup.natCard_fin_five]
    refine le_antisymm ?_ (by simpa [hidx] using inv_index_center_le_chermakDelgadoRatio G)
    by_contra! hnot
    have := isSolvable_of_one_sixtieth_lt_chermakDelgadoRatio hnot
    exact Group.IsNonabelianSimple.not_isSolvable
      (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

/-- Characterization of commutativity, supersolvability, and solvability of a finite group $G$
via the Chermak–Delgado ratio $f(G) = m(G) / \lvert G \rvert^2$. -/
theorem theorem_1_1 (G : Type*) [Group G] [Finite G] :
    (((1 : ℚ) / 4 < chermakDelgadoRatio G → IsMulCommutative G) ∧
      (chermakDelgadoRatio G = 1 / 4 ↔
        ∃ H : Subgroup G, H.index = 2 ∧ Subgroup.centralizer (H : Set G) = H)) ∧
    (((1 : ℚ) / 9 < chermakDelgadoRatio G → Group.IsSupersolvable G) ∧
      (chermakDelgadoRatio G = 1 / 9 →
        ∃ H : Subgroup G, H.index = 3 ∧ Subgroup.centralizer (H : Set G) = H)) ∧
    (((1 : ℚ) / 60 < chermakDelgadoRatio G → Group.IsSolvable G) ∧
      (chermakDelgadoRatio G = 1 / 60 ↔
        Nonempty ((G ⧸ Subgroup.center G) ≃* alternatingGroup (Fin 5)))) :=
  ⟨⟨isMulCommutative_of_one_fourth_lt_chermakDelgadoRatio, chermakDelgadoRatio_eq_one_fourth_iff⟩,
   ⟨isSupersolvable_of_one_ninth_lt_chermakDelgadoRatio,
    exists_selfCentralizing_index_three_of_chermakDelgadoRatio_eq_one_ninth⟩,
   ⟨isSolvable_of_one_sixtieth_lt_chermakDelgadoRatio, chermakDelgadoRatio_eq_one_sixtieth_iff⟩⟩

end Theorem11

end Papers.arxiv_2607_19588
