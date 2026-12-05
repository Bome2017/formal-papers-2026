module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Fernandes, Claudio Qureshi, Lucas
   Reis, Sávio Ribas, "On a class of combinatorial group invariants", arXiv:2609.20516,
   https://arxiv.org/abs/2609.20516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_20516.Defs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Compatible Systems of Generators

Formalization of the existence theorem and basic properties of compatible systems of generators
for finite groups (Fernandes, Qureshi, Reis, and Ribas, *On a class of combinatorial group
invariants*):

* `IsCompatibleSystem.pow_index_eq` and `IsCompatibleSystem.pow_prime_mem`: power-compatibility
  consequences used in downstream structural theorems.
* `exists_compatibleSystem_full`: every finite group admits a compatible system of generators.
* `exists_compatibleSystem`: every nonempty family of cyclic subgroups of a finite group admits
  a compatible system of generators.
* `not_compatibleSystem_zmod2_zmod4_five` and `example_compatibleSystem_zmod2_zmod4`: disproof
  of the five-element example for $\mathbb{Z}_2 \times \mathbb{Z}_4$ (which omits $(1, 2)$) and
  verification of the repaired six-element compatible system.
-/

public section

namespace Papers.arxiv_2609_20516

open Subgroup

/-! ### 1. Downstream Properties of Compatible Systems -/

/-- If `g₁, g₂` belong to a compatible system of generators `S` and `⟨g₂⟩ ≤ ⟨g₁⟩`, then raising
`g₁` to the index `|⟨g₁⟩| / |⟨g₂⟩|` yields `g₂`. -/
theorem IsCompatibleSystem.pow_index_eq {G : Type*} [Group G] [Finite G]
    {F : Set (Subgroup G)} {S : Set G} (hS : IsCompatibleSystem F S)
    {g₁ g₂ : G} (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S)
    (hle : Subgroup.zpowers g₂ ≤ Subgroup.zpowers g₁) :
    g₁ ^ (Nat.card (Subgroup.zpowers g₁) / Nat.card (Subgroup.zpowers g₂)) = g₂ := by
  have hcomp := (isCompatibleSystem_iff.mp hS).2.2.2 g₁ hg₁ g₂ hg₂
  have hinf : (Subgroup.zpowers g₁ ⊓ Subgroup.zpowers g₂ : Subgroup G) = Subgroup.zpowers g₂ :=
    inf_eq_right.mpr hle
  rw [hinf, Nat.div_self Nat.card_pos, pow_one] at hcomp
  exact hcomp

/-- If `S` is a compatible system of generators for the family of cyclic `p`-subgroups of a
finite group `G`, then `g ^ p ∈ S` for every non-identity `g ∈ S`. -/
theorem IsCompatibleSystem.pow_prime_mem {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {S : Set G}
    (hS : IsCompatibleSystem (pCyclicSubgroups G p) S)
    {g : G} (hg : g ∈ S) (hne : g ≠ 1) :
    g ^ p ∈ S := by
  have hS' := isCompatibleSystem_iff.mp hS
  have hmem : Subgroup.zpowers g ∈ pCyclicSubgroups G p := hS'.2.1 g hg
  rcases (mem_pCyclicSubgroups_iff.mp hmem).2 with ⟨i, hi⟩
  have hord : orderOf g = p ^ i := by rw [← Nat.card_zpowers, hi]
  have hi_ne : i ≠ 0 := by
    intro h0; subst h0
    simp only [pow_zero, orderOf_eq_one_iff] at hord
    exact hne hord
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_ne
  have hord_pow : orderOf (g ^ p) = p ^ k := by
    rw [orderOf_pow' g hp.ne_zero, hord,
      Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero k)),
      pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hDp : Subgroup.zpowers (g ^ p) ∈ pCyclicSubgroups G p :=
    mem_pCyclicSubgroups_iff.mpr
      ⟨Group.zpowers_mem_cyclicSubgroups (g ^ p), k, by rw [Nat.card_zpowers, hord_pow]⟩
  obtain ⟨g₂, ⟨hg₂S, hg₂eq⟩, _⟩ := hS'.2.2.1 (Subgroup.zpowers (g ^ p)) hDp
  have hle : Subgroup.zpowers g₂ ≤ Subgroup.zpowers g := by
    rw [hg₂eq, Subgroup.zpowers_le]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) p
  have hpow := hS.pow_index_eq hg hg₂S hle
  have hidx : Nat.card (Subgroup.zpowers g) / Nat.card (Subgroup.zpowers g₂) = p := by
    rw [hg₂eq, Nat.card_zpowers, Nat.card_zpowers, hord, hord_pow, pow_succ]
    exact Nat.mul_div_cancel_left p (pow_pos hp.pos k)
  rw [hidx] at hpow
  exact hpow ▸ hg₂S

/-! ### 2. Private Arithmetic and Cyclic-Subgroup Helpers -/

private lemma exists_zpowers_eq {G : Type*} [Group G] {C : Subgroup G} (hC : IsCyclic C) :
    ∃ g : G, Subgroup.zpowers g = C := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := hC
  refine ⟨g, le_antisymm (Subgroup.zpowers_le.mpr hg) fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
  exact ⟨k, by simpa using congrArg Subtype.val hk⟩

private lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {D C : Subgroup G} (h : D < C) :
    Nat.card D < Nat.card C := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective
    (fun x : D ↦ (⟨x.1, h.le x.2⟩ : C))
    (fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val : C → G) hxy)) ?_
  intro hsurj
  apply h.ne
  refine le_antisymm h.le fun x hx ↦ ?_
  obtain ⟨⟨y, hy⟩, hxy⟩ := hsurj ⟨x, hx⟩
  have : y = x := congrArg (Subtype.val : C → G) hxy
  exact this ▸ hy

private lemma eq_of_le_of_card_eq {G : Type*} [Group G] [Finite G] {D C : Subgroup G}
    (hle : D ≤ C) (hcard : Nat.card D = Nat.card C) : D = C := by
  by_contra hne
  exact (card_lt_of_lt (lt_of_le_of_ne hle hne)).ne hcard

private lemma le_zpowers_pow_of_card_dvd {G : Type*} [Group G] [Finite G]
    {g₀ : G} {D : Subgroup G} {q : ℕ}
    (hle : D ≤ Subgroup.zpowers g₀) (hq : q ∣ orderOf g₀)
    (hdvd : Nat.card D ∣ orderOf g₀ / q) :
    D ≤ Subgroup.zpowers (g₀ ^ q) := by
  intro d hd
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hle hd)
  have hd_ord : orderOf d ∣ Nat.card D := by
    have hsub : orderOf (⟨d, hd⟩ : D) ∣ Nat.card D := orderOf_dvd_natCard (⟨d, hd⟩ : D)
    simpa [Subgroup.orderOf_coe] using hsub
  have hd_pow : d ^ (orderOf g₀ / q) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hd_ord.trans hdvd)
  have hzpow : g₀ ^ (k * (orderOf g₀ / q : ℕ)) = 1 := by
    rw [zpow_mul, hk, zpow_natCast, hd_pow]
  have hord_dvd : (orderOf g₀ : ℤ) ∣ k * (orderOf g₀ / q : ℕ) :=
    orderOf_dvd_iff_zpow_eq_one.mpr hzpow
  have hord_pos : 0 < orderOf g₀ := orderOf_pos g₀
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq hord_pos
  have hdiv_pos : 0 < orderOf g₀ / q := Nat.div_pos (Nat.le_of_dvd hord_pos hq) hq_pos
  have hmul : (orderOf g₀ : ℤ) = (q : ℤ) * (orderOf g₀ / q : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' hq).symm
  rw [hmul] at hord_dvd
  have hq_dvd_k : (q : ℤ) ∣ k :=
    (mul_dvd_mul_iff_right (by positivity : ((orderOf g₀ / q : ℕ) : ℤ) ≠ 0)).mp hord_dvd
  obtain ⟨m, rfl⟩ := hq_dvd_k
  exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← zpow_natCast, ← zpow_mul, hk]⟩

private lemma inf_zpowers_pow_eq {G : Type*} [Group G]
    {g₀ : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hq_dvd : q ∣ orderOf g₀) :
    (Subgroup.zpowers (g₀ ^ p) ⊓ Subgroup.zpowers (g₀ ^ q) : Subgroup G) =
      Subgroup.zpowers (g₀ ^ (p * q)) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hx.1
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hx.2
    have heq : g₀ ^ ((p : ℤ) * a - (q : ℤ) * b) = 1 := by
      rw [zpow_sub, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ha, hb, mul_inv_cancel]
    have hdvd_ord : (orderOf g₀ : ℤ) ∣ (p : ℤ) * a - (q : ℤ) * b :=
      orderOf_dvd_iff_zpow_eq_one.mpr heq
    have hq_dvd_sub : (q : ℤ) ∣ (p : ℤ) * a - (q : ℤ) * b :=
      (Int.natCast_dvd_natCast.mpr hq_dvd).trans hdvd_ord
    have hq_dvd_pa : (q : ℤ) ∣ (p : ℤ) * a := by
      have := dvd_add hq_dvd_sub (dvd_mul_right (q : ℤ) b)
      simpa using this
    have hcop : IsCoprime (q : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hp).mpr hpq.symm)
    obtain ⟨c, rfl⟩ := hcop.dvd_of_dvd_mul_left hq_dvd_pa
    refine Subgroup.mem_zpowers_iff.mpr ⟨c, ?_⟩
    rw [← ha, pow_mul, ← zpow_natCast (g₀ ^ p) q, ← zpow_mul]
  · refine le_inf ?_ ?_
    · rw [Subgroup.zpowers_le, pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) q
    · rw [Subgroup.zpowers_le, mul_comm, pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) p

private lemma exists_modEq_finset {ι : Type*} (s : Finset ι) (a m : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ Nat.Coprime (m i) (m j))) :
    ∃ x : ℕ, ∀ i ∈ s, x ≡ a i [MOD m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s' hi ih =>
    have hcop' : Set.Pairwise (s' : Set ι) (fun j k ↦ Nat.Coprime (m j) (m k)) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i s'))
    obtain ⟨y, hy⟩ := ih hcop'
    have hcop_i : Nat.Coprime (m i) (∏ j ∈ s', m j) :=
      Nat.Coprime.prod_right fun j hj ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self i s'))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ hi (h ▸ hj))
    let z := Nat.chineseRemainder hcop_i (a i) y
    refine ⟨z.val, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact z.property.1
    · exact (z.property.2.of_dvd (Finset.dvd_prod_of_mem m hj')).trans (hy j hj')

private lemma modEq_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) {a b : ℕ}
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ Nat.Coprime (m i) (m j)))
    (h : ∀ i ∈ s, a ≡ b [MOD m i]) :
    a ≡ b [MOD ∏ i ∈ s, m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i s' hi ih =>
    rw [Finset.prod_insert hi]
    have hcop' : Set.Pairwise (s' : Set ι) (fun j k ↦ Nat.Coprime (m j) (m k)) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i s'))
    have hcop_i : Nat.Coprime (m i) (∏ j ∈ s', m j) :=
      Nat.Coprime.prod_right fun j hj ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self i s'))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h' ↦ hi (h' ▸ hj))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_i).mp
      ⟨h i (Finset.mem_insert_self i s'),
        ih hcop' (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))⟩

private lemma exists_nat_pow_and_coprime {G : Type*} [Group G] [Finite G]
    {x y : G} (hgen : Subgroup.zpowers y = Subgroup.zpowers x) :
    ∃ h : ℕ, x ^ h = y ∧ Nat.Coprime h (orderOf x) := by
  by_cases hx1 : orderOf x = 1
  · have hx : x = 1 := orderOf_eq_one_iff.mp hx1
    have hy : y = 1 := by
      have : y ∈ Subgroup.zpowers (1 : G) := hx ▸ hgen ▸ Subgroup.mem_zpowers y
      simpa using this
    exact ⟨1, by simp [hx, hy], by simp [hx1]⟩
  · have hy : y ∈ Subgroup.zpowers x := hgen ▸ Subgroup.mem_zpowers y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hord_pos : 0 < orderOf x := orderOf_pos x
    have hmod_nonneg : 0 ≤ k % (orderOf x : ℤ) := Int.emod_nonneg k (by positivity)
    set h : ℕ := (k % (orderOf x : ℤ)).toNat
    have hpow : x ^ h = y := by
      rw [← hk, ← zpow_mod_orderOf x k, ← zpow_natCast,
        Int.toNat_of_nonneg hmod_nonneg]
    have hord_eq : orderOf y = orderOf x := by
      rw [← Nat.card_zpowers, ← Nat.card_zpowers, hgen]
    have hh_ne : h ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hpow
      rw [← hpow, orderOf_one] at hord_eq
      exact hx1 hord_eq.symm
    have h1 : orderOf (x ^ h) = orderOf x / Nat.gcd (orderOf x) h := orderOf_pow' x hh_ne
    rw [hpow, hord_eq] at h1
    have hdvd : Nat.gcd (orderOf x) h ∣ orderOf x := Nat.gcd_dvd_left _ _
    have hmul : Nat.gcd (orderOf x) h * orderOf x = 1 * orderOf x := calc
      Nat.gcd (orderOf x) h * orderOf x
          = Nat.gcd (orderOf x) h * (orderOf x / Nat.gcd (orderOf x) h) :=
              congrArg (Nat.gcd (orderOf x) h * ·) h1
      _ = orderOf x := Nat.mul_div_cancel' hdvd
      _ = 1 * orderOf x := (one_mul _).symm
    exact ⟨h, hpow, Nat.coprime_comm.mp (Nat.eq_of_mul_eq_mul_right hord_pos hmul)⟩

/-! ### 3. Extension Step and Main Existence Theorems -/

private lemma extend_compatibleSystem {G : Type*} [Group G] [Finite G]
    {F : Set (Subgroup G)} {S : Set G} {C : Subgroup G}
    (hHer : IsHereditary F) (hS : IsCompatibleSystem F S)
    (hC_cyc : C ∈ Group.cyclicSubgroups G) (hC_not : C ∉ F)
    (hC_min : ∀ D : Subgroup G, D < C → D ∈ F) :
    ∃ γ : G, IsCompatibleSystem (insert C F) (insert γ S) := by
  classical
  have hHer' := isHereditary_iff.mp hHer
  have hS' := isCompatibleSystem_iff.mp hS
  have hS_from_γ : ∀ γ : G, Subgroup.zpowers γ = C →
      (∀ h ∈ S,
        γ ^ (Nat.card C / Nat.card (C ⊓ Subgroup.zpowers h : Subgroup G)) =
        h ^ (Nat.card (Subgroup.zpowers h) /
              Nat.card (C ⊓ Subgroup.zpowers h : Subgroup G))) →
      IsCompatibleSystem (insert C F) (insert γ S) := by
    intro γ hγ_gen hγ_comp
    refine isCompatibleSystem_iff.mpr ⟨Set.insert_nonempty C F, ?_, ?_, ?_⟩
    · intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hgS
      · exact Set.mem_insert_iff.mpr (Or.inl hγ_gen)
      · exact Set.mem_insert_of_mem C (hS'.2.1 g hgS)
    · intro D hD
      rcases Set.mem_insert_iff.mp hD with rfl | hDF
      · refine ⟨γ, ⟨Set.mem_insert γ S, hγ_gen⟩, ?_⟩
        rintro g ⟨hg, hgeq⟩
        rcases Set.mem_insert_iff.mp hg with rfl | hgS
        · rfl
        · exact absurd (hgeq ▸ hS'.2.1 g hgS) hC_not
      · obtain ⟨g, ⟨hgS, hgeq⟩, huniq⟩ := hS'.2.2.1 D hDF
        refine ⟨g, ⟨Set.mem_insert_of_mem γ hgS, hgeq⟩, ?_⟩
        rintro g' ⟨hg', hgeq'⟩
        rcases Set.mem_insert_iff.mp hg' with rfl | hg'S
        · exact absurd (hγ_gen.symm.trans hgeq' ▸ hDF) hC_not
        · exact huniq g' ⟨hg'S, hgeq'⟩
    · intro g₁ hg₁ g₂ hg₂
      rcases Set.mem_insert_iff.mp hg₁ with rfl | hg₁S <;>
        rcases Set.mem_insert_iff.mp hg₂ with rfl | hg₂S
      · rfl
      · simpa [hγ_gen] using hγ_comp g₂ hg₂S
      · simpa [hγ_gen, inf_comm] using (hγ_comp g₁ hg₁S).symm
      · exact hS'.2.2.2 g₁ hg₁S g₂ hg₂S
  have hC_ne_bot : C ≠ ⊥ := fun hbot ↦ hC_not (hbot ▸ bot_mem_of_isHereditary hHer)
  obtain ⟨g₀, hg₀⟩ := exists_zpowers_eq hC_cyc
  set n : ℕ := Nat.card C
  have hord_g₀ : orderOf g₀ = n := by rw [← Nat.card_zpowers, hg₀]
  have hn_pos : 0 < n := Nat.card_pos
  have hn_gt_one : 1 < n := by
    by_contra hle
    have hn1 : n = 1 := by omega
    apply hC_ne_bot
    exact (eq_of_le_of_card_eq bot_le (by simpa [n] using hn1.symm)).symm
  -- Case 1: n is prime.
  by_cases hn_prime : n.Prime
  · refine ⟨g₀, hS_from_γ g₀ hg₀ fun h hh ↦ ?_⟩
    set H := Subgroup.zpowers h
    have hHF : H ∈ F := hS'.2.1 h hh
    have hinf_lt : C ⊓ H < C :=
      lt_of_le_of_ne inf_le_left fun heq ↦ hC_not (hHer'.2.2 H hHF C (heq ▸ inf_le_right))
    have hcard_one : Nat.card (C ⊓ H : Subgroup G) = 1 :=
      (hn_prime.eq_one_or_self_of_dvd _ (Subgroup.card_dvd_of_le inf_le_left)).resolve_right
        (card_lt_of_lt hinf_lt).ne
    rw [hcard_one, Nat.div_one, Nat.div_one, ← hord_g₀, pow_orderOf_eq_one,
      Nat.card_zpowers, pow_orderOf_eq_one]
  -- Case 2: n is composite.
  · have hCq_mem : ∀ q ∈ n.primeFactors, Subgroup.zpowers (g₀ ^ q) ∈ F := by
      intro q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd := Nat.dvd_of_mem_primeFactors hq
      apply hC_min
      refine lt_of_le_of_ne ?_ fun heq ↦ ?_
      · rw [← hg₀, Subgroup.zpowers_le]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g₀) q
      have hcard_eq : Nat.card (Subgroup.zpowers (g₀ ^ q)) = n := by rw [heq]
      rw [Nat.card_zpowers, orderOf_pow' g₀ hq_prime.ne_zero, hord_g₀,
        Nat.gcd_eq_right hq_dvd] at hcard_eq
      exact (Nat.div_lt_self hn_pos hq_prime.one_lt).ne hcard_eq
    have hex_g : ∀ q : ℕ, q ∈ n.primeFactors →
        ∃ g ∈ S, Subgroup.zpowers g = Subgroup.zpowers (g₀ ^ q) := fun q hq ↦ by
      obtain ⟨g, ⟨hgS, hgeq⟩, _⟩ := hS'.2.2.1 _ (hCq_mem q hq)
      exact ⟨g, hgS, hgeq⟩
    let g_of : ℕ → G := fun q ↦
      if hq : q ∈ n.primeFactors then (hex_g q hq).choose else 1
    have hg_mem : ∀ q ∈ n.primeFactors, g_of q ∈ S := fun q hq ↦ by
      simp only [g_of, hq, ↓reduceDIte]; exact (hex_g q hq).choose_spec.1
    have hg_gen : ∀ q ∈ n.primeFactors,
        Subgroup.zpowers (g_of q) = Subgroup.zpowers (g₀ ^ q) := fun q hq ↦ by
      simp only [g_of, hq, ↓reduceDIte]; exact (hex_g q hq).choose_spec.2
    have hord_gq : ∀ q ∈ n.primeFactors, orderOf (g₀ ^ q) = n / q := fun q hq ↦ by
      rw [orderOf_pow' g₀ (Nat.prime_of_mem_primeFactors hq).ne_zero, hord_g₀,
        Nat.gcd_eq_right (Nat.dvd_of_mem_primeFactors hq)]
    have hex_h : ∀ q : ℕ, q ∈ n.primeFactors →
        ∃ k : ℕ, (g₀ ^ q) ^ k = g_of q ∧ Nat.Coprime k (n / q) := fun q hq ↦ by
      simpa [hord_gq q hq] using exists_nat_pow_and_coprime (hg_gen q hq)
    let h_of : ℕ → ℕ := fun q ↦
      if hq : q ∈ n.primeFactors then (hex_h q hq).choose else 1
    have hh_pow : ∀ q ∈ n.primeFactors, g₀ ^ (q * h_of q) = g_of q := fun q hq ↦ by
      simp only [h_of, hq, ↓reduceDIte]; rw [pow_mul]; exact (hex_h q hq).choose_spec.1
    have hh_cop : ∀ q ∈ n.primeFactors, Nat.Coprime (h_of q) (n / q) := fun q hq ↦ by
      simp only [h_of, hq, ↓reduceDIte]; exact (hex_h q hq).choose_spec.2
    have hex_P : ∃ P : ℕ, Nat.Coprime P n ∧
        ∀ q ∈ n.primeFactors, P ≡ h_of q [MOD n / q] := by
      have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn_gt_one
      by_cases hcard1 : n.primeFactors.card = 1
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
        have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
        have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
        have hp_dvd_div : p ∣ n / p := by
          have hfac : n = p ^ (n.factorization p) := by
            have := Nat.prod_primeFactors_pow_factorization hn_pos.ne'
            rw [hp_eq, Finset.prod_singleton] at this; exact this
          have he_ge : 2 ≤ n.factorization p := by
            by_contra hlt
            have he_pos : 1 ≤ n.factorization p :=
              (hp_prime.dvd_iff_one_le_factorization hn_pos.ne').mp hp_dvd
            have he1 : n.factorization p = 1 := by omega
            rw [he1, pow_one] at hfac; exact hn_prime (hfac ▸ hp_prime)
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le he_ge
          rw [hfac, hm, show 2 + m = (m + 1) + 1 by omega, pow_succ,
            Nat.mul_div_cancel _ hp_prime.pos]
          exact dvd_pow_self p (Nat.succ_ne_zero m)
        refine ⟨h_of p, ?_, fun q hq ↦ by rw [hp_eq, Finset.mem_singleton] at hq; subst hq; rfl⟩
        have hcop_div := hh_cop p hp_mem
        rw [← Nat.mul_div_cancel' hp_dvd]
        exact (hcop_div.coprime_dvd_right hp_dvd_div).mul_right hcop_div
      · have hcard_gt : 1 < n.primeFactors.card :=
          Nat.lt_of_le_of_ne (Finset.Nonempty.card_pos hpf_ne) (Ne.symm hcard1)
        have hcompat : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
            h_of p ≡ h_of q [MOD n / (p * q)] := by
          intro p hp q hq hpq
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hq_prime := Nat.prime_of_mem_primeFactors hq
          have hp_dvd := Nat.dvd_of_mem_primeFactors hp
          have hq_dvd := Nat.dvd_of_mem_primeFactors hq
          have hpq_dvd : p * q ∣ n :=
            ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
          have hinf : (Subgroup.zpowers (g_of p) ⊓ Subgroup.zpowers (g_of q) : Subgroup G) =
              Subgroup.zpowers (g₀ ^ (p * q)) := by
            rw [hg_gen p hp, hg_gen q hq]
            exact inf_zpowers_pow_eq hp_prime hq_prime hpq (hord_g₀ ▸ hq_dvd)
          have hcard_inf : Nat.card (Subgroup.zpowers (g_of p) ⊓
              Subgroup.zpowers (g_of q) : Subgroup G) = n / (p * q) := by
            rw [hinf, Nat.card_zpowers,
              orderOf_pow' g₀ (mul_ne_zero hp_prime.ne_zero hq_prime.ne_zero),
              hord_g₀, Nat.gcd_eq_right hpq_dvd]
          have hcard_p : Nat.card (Subgroup.zpowers (g_of p)) = n / p := by
            rw [hg_gen p hp, Nat.card_zpowers, hord_gq p hp]
          have hcard_q : Nat.card (Subgroup.zpowers (g_of q)) = n / q := by
            rw [hg_gen q hq, Nat.card_zpowers, hord_gq q hq]
          obtain ⟨m, hm⟩ := hpq_dvd
          have hm_pos : 0 < m := by
            by_contra h0; have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hm; omega
          have hdiv_pq : n / (p * q) = m := by
            rw [hm, Nat.mul_div_cancel_left m (mul_pos hp_prime.pos hq_prime.pos)]
          have hdiv_p : n / p = q * m := by
            rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hp_prime.pos]
          have hdiv_q : n / q = p * m := by
            rw [hm, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
          have hcomp_pq := hS'.2.2.2 (g_of p) (hg_mem p hp) (g_of q) (hg_mem q hq)
          rw [hcard_p, hcard_q, hcard_inf, hdiv_p, hdiv_q, hdiv_pq,
            Nat.mul_div_cancel _ hm_pos, Nat.mul_div_cancel _ hm_pos,
            ← hh_pow p hp, ← hh_pow q hq, ← pow_mul, ← pow_mul] at hcomp_pq
          have hmod_n : p * h_of p * q ≡ q * h_of q * p [MOD n] := by
            rw [← hord_g₀]; exact pow_eq_pow_iff_modEq.mp hcomp_pq
          have hmod_mul : p * q * h_of p ≡ p * q * h_of q [MOD p * q * m] := by
            rw [← hm]; simpa [mul_assoc, mul_left_comm, mul_comm] using hmod_n
          rw [hdiv_pq]
          exact Nat.ModEq.mul_left_cancel' (mul_ne_zero hp_prime.ne_zero hq_prime.ne_zero) hmod_mul
        have hex_other : ∀ r : ℕ, r ∈ n.primeFactors → ∃ q ∈ n.primeFactors, q ≠ r := by
          intro r hr
          obtain ⟨q, hq⟩ : (n.primeFactors.erase r).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hr]; omega
          exact ⟨q, Finset.mem_of_mem_erase hq, Finset.ne_of_mem_erase hq⟩
        let q_of : ℕ → ℕ := fun r ↦
          if hr : r ∈ n.primeFactors then (hex_other r hr).choose else 1
        have hq_of_mem : ∀ r ∈ n.primeFactors, q_of r ∈ n.primeFactors := fun r hr ↦ by
          simp only [q_of, hr, ↓reduceDIte]; exact (hex_other r hr).choose_spec.1
        have hq_of_ne : ∀ r ∈ n.primeFactors, q_of r ≠ r := fun r hr ↦ by
          simp only [q_of, hr, ↓reduceDIte]; exact (hex_other r hr).choose_spec.2
        have hcop_pp : Set.Pairwise (n.primeFactors : Set ℕ)
            (fun r₁ r₂ ↦ Nat.Coprime (r₁ ^ n.factorization r₁) (r₂ ^ n.factorization r₂)) := by
          intro r₁ hr₁ r₂ hr₂ hne
          exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr₁)
            (Nat.prime_of_mem_primeFactors hr₂)).mpr hne).pow _ _
        obtain ⟨P, hP⟩ := exists_modEq_finset n.primeFactors
          (fun r ↦ h_of (q_of r)) (fun r ↦ r ^ n.factorization r) hcop_pp
        refine ⟨P, ?_, ?_⟩
        · rw [Nat.prod_primeFactors_pow_factorization hn_pos.ne']
          refine Nat.Coprime.prod_right fun r hr ↦ Nat.Coprime.pow_right _ ?_
          have hr_prime := Nat.prime_of_mem_primeFactors hr
          have hr_dvd := Nat.dvd_of_mem_primeFactors hr
          have hqr_mem := hq_of_mem r hr
          have hqr_prime := Nat.prime_of_mem_primeFactors hqr_mem
          have hqr_dvd := Nat.dvd_of_mem_primeFactors hqr_mem
          have hr_dvd_pp : r ∣ r ^ n.factorization r :=
            dvd_pow_self r (Nat.ne_of_gt
              ((hr_prime.dvd_iff_one_le_factorization hn_pos.ne').mp hr_dvd))
          have hP_mod_r : P ≡ h_of (q_of r) [MOD r] := (hP r hr).of_dvd hr_dvd_pp
          have hr_dvd_div : r ∣ n / q_of r := by
            have hmul : q_of r * r ∣ q_of r * (n / q_of r) := by
              rw [mul_comm, Nat.mul_div_cancel' hqr_dvd]
              exact ((Nat.coprime_primes hr_prime hqr_prime).mpr
                (hq_of_ne r hr).symm).mul_dvd_of_dvd_of_dvd hr_dvd hqr_dvd
            exact (Nat.mul_dvd_mul_iff_left hqr_prime.pos).mp hmul
          rw [Nat.Coprime, hP_mod_r.gcd_eq]
          exact (hh_cop (q_of r) hqr_mem).coprime_dvd_right hr_dvd_div
        · intro q hq
          have hq_prime := Nat.prime_of_mem_primeFactors hq
          have hq_dvd := Nat.dvd_of_mem_primeFactors hq
          have hdiv_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hq_dvd) hq_prime.pos
          rw [Nat.prod_primeFactors_pow_factorization hdiv_pos.ne']
          refine modEq_prod_of_pairwise_coprime (n / q).primeFactors
            (fun r ↦ r ^ (n / q).factorization r) ?_ ?_
          · intro r₁ hr₁ r₂ hr₂ hne
            exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr₁)
              (Nat.prime_of_mem_primeFactors hr₂)).mpr hne).pow _ _
          · intro r hr
            have hr_prime := Nat.prime_of_mem_primeFactors hr
            have hdiv_dvd_n : n / q ∣ n := Nat.div_dvd_of_dvd hq_dvd
            have hr_mem : r ∈ n.primeFactors :=
              Nat.primeFactors_mono hdiv_dvd_n hn_pos.ne' hr
            have hfac_le : (n / q).factorization r ≤ n.factorization r :=
              (Nat.factorization_le_iff_dvd hdiv_pos.ne' hn_pos.ne').mpr hdiv_dvd_n r
            refine ((hP r hr_mem).of_dvd (Nat.pow_dvd_pow r hfac_le)).trans ?_
            by_cases heq : q_of r = q
            · rw [heq]
            · have hqr_mem := hq_of_mem r hr_mem
              have hqr_prime := Nat.prime_of_mem_primeFactors hqr_mem
              have hqr_dvd := Nat.dvd_of_mem_primeFactors hqr_mem
              have hqr_dvd_div : q_of r ∣ n / q := by
                have hmul : q * q_of r ∣ q * (n / q) := by
                  rw [Nat.mul_div_cancel' hq_dvd]
                  exact ((Nat.coprime_primes hq_prime hqr_prime).mpr
                    (Ne.symm heq)).mul_dvd_of_dvd_of_dvd hq_dvd hqr_dvd
                exact (Nat.mul_dvd_mul_iff_left hq_prime.pos).mp hmul
              have hcop_rk : Nat.Coprime (r ^ (n / q).factorization r) (q_of r) :=
                ((Nat.coprime_primes hr_prime hqr_prime).mpr (hq_of_ne r hr_mem).symm).pow_left _
              have hmul_dvd : r ^ (n / q).factorization r * q_of r ∣ n / q :=
                hcop_rk.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (n / q) r) hqr_dvd_div
              have hrk_dvd : r ^ (n / q).factorization r ∣ n / (q_of r * q) := by
                rw [mul_comm, ← Nat.div_div_eq_div_mul]
                exact (Nat.dvd_div_iff_mul_dvd hqr_dvd_div).mpr
                  (by simpa [mul_comm] using hmul_dvd)
              exact (hcompat (q_of r) hqr_mem q hq heq).of_dvd hrk_dvd
    obtain ⟨P, hP_cop, hP_mod⟩ := hex_P
    set γ : G := g₀ ^ P
    have hγ_gen : Subgroup.zpowers γ = C := by
      refine eq_of_le_of_card_eq
        (by rw [← hg₀, Subgroup.zpowers_le]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g₀) P)
        ?_
      have hP_ne : P ≠ 0 := by intro h0; rw [h0, Nat.coprime_zero_left] at hP_cop; omega
      rw [Nat.card_zpowers, orderOf_pow' g₀ hP_ne, hord_g₀,
        Nat.coprime_comm.mp hP_cop, Nat.div_one]
    have hγ_pow : ∀ q ∈ n.primeFactors, γ ^ q = g_of q := by
      intro q hq
      have hmod : q * P ≡ q * h_of q [MOD n] := by
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)]
        exact (hP_mod q hq).mul_left' q
      rw [← hh_pow q hq, ← pow_mul, mul_comm P q]
      exact pow_eq_pow_iff_modEq.mpr (hord_g₀.symm ▸ hmod)
    refine ⟨γ, hS_from_γ γ hγ_gen fun h hh ↦ ?_⟩
    set H := Subgroup.zpowers h
    have hHF : H ∈ F := hS'.2.1 h hh
    have hinf_lt : C ⊓ H < C :=
      lt_of_le_of_ne inf_le_left fun heq ↦ hC_not (hHer'.2.2 H hHF C (heq ▸ inf_le_right))
    have hinf_dvd : Nat.card (C ⊓ H : Subgroup G) ∣ n := Subgroup.card_dvd_of_le inf_le_left
    have hquot_gt : 1 < n / Nat.card (C ⊓ H : Subgroup G) := by
      have hmul := Nat.mul_div_cancel' hinf_dvd
      have hlt := card_lt_of_lt hinf_lt
      have hpos : 0 < Nat.card (C ⊓ H : Subgroup G) := Nat.card_pos
      nlinarith
    obtain ⟨q, hq_prime, hq_dvd_quot⟩ := Nat.exists_prime_and_dvd hquot_gt.ne'
    have hq_dvd_n : q ∣ n := hq_dvd_quot.trans (Nat.div_dvd_of_dvd hinf_dvd)
    have hq_mem : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_n, hn_pos.ne'⟩
    have hinf_dvd_div : Nat.card (C ⊓ H : Subgroup G) ∣ n / q := by
      have h2 : q * Nat.card (C ⊓ H : Subgroup G) ∣ q * (n / q) := by
        rw [Nat.mul_div_cancel' hq_dvd_n, ← Nat.mul_div_cancel' hinf_dvd, mul_comm]
        exact Nat.mul_dvd_mul_left _ hq_dvd_quot
      exact (Nat.mul_dvd_mul_iff_left hq_prime.pos).mp h2
    have hinf_le_Cq : C ⊓ H ≤ Subgroup.zpowers (g₀ ^ q) :=
      le_zpowers_pow_of_card_dvd (hg₀ ▸ inf_le_left) (hord_g₀ ▸ hq_dvd_n)
        (hord_g₀ ▸ hinf_dvd_div)
    have hCq_le_C : Subgroup.zpowers (g_of q) ≤ C := by
      rw [hg_gen q hq_mem, ← hg₀, Subgroup.zpowers_le]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g₀) q
    have hinf_eq : (Subgroup.zpowers (g_of q) ⊓ H : Subgroup G) = C ⊓ H :=
      le_antisymm (inf_le_inf_right H hCq_le_C)
        (le_inf (hg_gen q hq_mem ▸ hinf_le_Cq) inf_le_right)
    have hcard_Cq : Nat.card (Subgroup.zpowers (g_of q)) = n / q := by
      rw [hg_gen q hq_mem, Nat.card_zpowers, hord_gq q hq_mem]
    have hidx : n / Nat.card (C ⊓ H : Subgroup G) =
        q * (Nat.card (Subgroup.zpowers (g_of q)) / Nat.card (C ⊓ H : Subgroup G)) := by
      rw [hcard_Cq, ← Nat.mul_div_assoc q hinf_dvd_div, Nat.mul_div_cancel' hq_dvd_n]
    calc
      γ ^ (n / Nat.card (C ⊓ H : Subgroup G))
          = (γ ^ q) ^ (Nat.card (Subgroup.zpowers (g_of q)) /
              Nat.card (C ⊓ H : Subgroup G)) := by rw [hidx, pow_mul]
      _ = (g_of q) ^ (Nat.card (Subgroup.zpowers (g_of q)) /
              Nat.card (Subgroup.zpowers (g_of q) ⊓ H : Subgroup G)) := by
            rw [hγ_pow q hq_mem, hinf_eq]
      _ = h ^ (Nat.card H / Nat.card (Subgroup.zpowers (g_of q) ⊓ H : Subgroup G)) :=
            hS'.2.2.2 (g_of q) (hg_mem q hq_mem) h hh
      _ = h ^ (Nat.card H / Nat.card (C ⊓ H : Subgroup G)) := by rw [hinf_eq]

/-- Every finite group admits a compatible system of generators. -/
theorem exists_compatibleSystem_full (G : Type*) [Group G] [Finite G] :
    ∃ S : Set G, IsCompatibleSystemForGroup G S := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G ↦ (H : Set G))
    (fun H₁ H₂ h ↦ SetLike.ext' h)
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let Θ : Finset (Finset (Subgroup G)) := Finset.univ.filter fun F ↦
    IsHereditary (F : Set (Subgroup G)) ∧ ∃ S : Set G, IsCompatibleSystem (F : Set (Subgroup G)) S
  have hbot_mem : ({⊥} : Finset (Subgroup G)) ∈ Θ := by
    simp only [Θ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_singleton,
      isHereditary_iff, isCompatibleSystem_iff]
    refine ⟨⟨Set.singleton_nonempty ⊥, ?_, ?_⟩, {1}, Set.singleton_nonempty ⊥, ?_, ?_, ?_⟩
    · intro C hC; rw [Set.mem_singleton_iff.mp hC]; exact Group.bot_mem_cyclicSubgroups G
    · intro C hC C₀ hle
      rw [Set.mem_singleton_iff.mp hC] at hle
      exact Set.mem_singleton_iff.mpr (le_bot_iff.mp hle)
    · intro g hg; rw [Set.mem_singleton_iff.mp hg]; simp
    · intro C hC
      rw [Set.mem_singleton_iff.mp hC]
      exact ⟨1, ⟨Set.mem_singleton 1, by simp⟩, fun g hg ↦ Set.mem_singleton_iff.mp hg.1⟩
    · intro g₁ hg₁ g₂ hg₂
      rw [Set.mem_singleton_iff.mp hg₁, Set.mem_singleton_iff.mp hg₂]
  obtain ⟨F, hFΘ, hFmax⟩ := Finset.exists_max_image Θ Finset.card ⟨{⊥}, hbot_mem⟩
  simp only [Θ, Finset.mem_filter, Finset.mem_univ, true_and] at hFΘ
  rcases hFΘ with ⟨hF_her, S, hS⟩
  have hF_her' := isHereditary_iff.mp hF_her
  suffices hF_eq : (F : Set (Subgroup G)) = Group.cyclicSubgroups G by
    exact ⟨S, isCompatibleSystemForGroup_iff.mpr (hF_eq ▸ hS)⟩
  by_contra hne
  have hdiff_ne : (Finset.univ.filter fun C : Subgroup G ↦
      C ∈ Group.cyclicSubgroups G ∧ C ∉ F).Nonempty := by
    by_contra hemp
    apply hne
    refine Set.Subset.antisymm hF_her'.2.1 fun C hC ↦ ?_
    by_contra hCnot
    exact hemp ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC, hCnot⟩⟩
  obtain ⟨C, hC_filt, hC_min⟩ := Finset.exists_min_image _ (fun C : Subgroup G ↦ Nat.card C)
    hdiff_ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC_filt
  rcases hC_filt with ⟨hC_cyc, hC_notF⟩
  have hproper_mem : ∀ D : Subgroup G, D < C → D ∈ (F : Set (Subgroup G)) := by
    intro D hD
    by_contra hDnot
    have : IsCyclic C := hC_cyc
    have hD_cyc : D ∈ Group.cyclicSubgroups G := isCyclic_of_le hD.le
    have hle := hC_min D (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hD_cyc, hDnot⟩)
    exact (card_lt_of_lt hD).not_ge hle
  obtain ⟨γ, hS'⟩ := extend_compatibleSystem hF_her hS hC_cyc hC_notF hproper_mem
  have hF'_her : IsHereditary ((insert C F : Finset (Subgroup G)) : Set (Subgroup G)) := by
    rw [Finset.coe_insert, isHereditary_iff]
    refine ⟨Set.insert_nonempty C _, Set.insert_subset hC_cyc hF_her'.2.1, ?_⟩
    intro D hD D₀ hle
    rcases Set.mem_insert_iff.mp hD with rfl | hDF
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hproper_mem D₀ hlt)
    · exact Set.mem_insert_of_mem _ (hF_her'.2.2 D hDF D₀ hle)
  have hF'_mem : insert C F ∈ Θ := by
    simp only [Θ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hF'_her, insert γ S, by simpa [Finset.coe_insert] using hS'⟩
  have hle_card := hFmax (insert C F) hF'_mem
  rw [Finset.card_insert_of_notMem hC_notF] at hle_card
  omega

/-- Every nonempty subfamily of cyclic subgroups of a finite group admits a compatible system of
generators. -/
theorem exists_compatibleSystem {G : Type*} [Group G] [Finite G]
    {F : Set (Subgroup G)} (hF_ne : F.Nonempty) (hF_sub : F ⊆ Group.cyclicSubgroups G) :
    ∃ S : Set G, IsCompatibleSystem F S := by
  obtain ⟨S₀, hS₀⟩ := exists_compatibleSystem_full G
  have hS₀' := isCompatibleSystem_iff.mp (isCompatibleSystemForGroup_iff.mp hS₀)
  refine ⟨{g ∈ S₀ | Subgroup.zpowers g ∈ F},
    isCompatibleSystem_iff.mpr ⟨hF_ne, fun _ hg ↦ hg.2, ?_, ?_⟩⟩
  · intro C hC
    obtain ⟨g, ⟨hgS₀, hgeq⟩, huniq⟩ := hS₀'.2.2.1 C (hF_sub hC)
    refine ⟨g, ⟨⟨hgS₀, hgeq.symm ▸ hC⟩, hgeq⟩, ?_⟩
    rintro g' ⟨⟨hg'S₀, _⟩, hgeq'⟩
    exact huniq g' ⟨hg'S₀, hgeq'⟩
  · intro g₁ hg₁ g₂ hg₂
    exact hS₀'.2.2.2 g₁ hg₁.1 g₂ hg₂.1

/-! ### 4. Concrete Example on $\mathbb{Z}_2 \times \mathbb{Z}_4$ -/

private abbrev Z2xZ4 := Multiplicative (ZMod 2 × ZMod 4)

private lemma z2xz4_pow_four (g : Z2xZ4) : g ^ 4 = 1 := by
  change Multiplicative.ofAdd (4 • Multiplicative.toAdd g) = Multiplicative.ofAdd (0, 0)
  congr 1
  rcases Multiplicative.toAdd g with ⟨u, v⟩
  fin_cases u <;> fin_cases v <;> decide

private lemma mem_zpowers_z2xz4_iff (g x : Z2xZ4) :
    x ∈ Subgroup.zpowers g ↔ ∃ k : Fin 4, g ^ (k : ℕ) = x := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h4 : (4 : ℤ) ≠ 0 := by decide
    have hnonneg : 0 ≤ k % 4 := Int.emod_nonneg k h4
    have hlt : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    refine ⟨⟨(k % 4).toNat, by omega⟩, ?_⟩
    have hdiv : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
    conv_rhs => rw [hdiv, zpow_add, zpow_mul]
    have hg4 : g ^ (4 : ℤ) = 1 := by simpa using z2xz4_pow_four g
    rw [hg4, one_zpow, one_mul, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  · rintro ⟨k, rfl⟩
    exact Subgroup.mem_zpowers_iff.mpr ⟨k.val, by simp⟩

private lemma z2xz4_zpowers_eq_iff (g₁ g₂ : Z2xZ4) :
    Subgroup.zpowers g₁ = Subgroup.zpowers g₂ ↔
      ∀ x : Z2xZ4, (∃ k : Fin 4, g₁ ^ (k : ℕ) = x) ↔ (∃ k : Fin 4, g₂ ^ (k : ℕ) = x) := by
  constructor
  · intro h x; rw [← mem_zpowers_z2xz4_iff, ← mem_zpowers_z2xz4_iff, h]
  · intro h; ext x; rw [mem_zpowers_z2xz4_iff, mem_zpowers_z2xz4_iff]; exact h x

private lemma z2xz4_card_zpowers (g : Z2xZ4) :
    Nat.card (Subgroup.zpowers g) =
      (Finset.univ.filter fun x : Z2xZ4 ↦ ∃ k : Fin 4, g ^ (k : ℕ) = x).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zpowers_z2xz4_iff]

private lemma z2xz4_card_inf_zpowers (g₁ g₂ : Z2xZ4) :
    Nat.card (Subgroup.zpowers g₁ ⊓ Subgroup.zpowers g₂ : Subgroup Z2xZ4) =
      (Finset.univ.filter fun x : Z2xZ4 ↦
        (∃ k : Fin 4, g₁ ^ (k : ℕ) = x) ∧ (∃ k : Fin 4, g₂ ^ (k : ℕ) = x)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_inf,
    mem_zpowers_z2xz4_iff]

/-- Disproof of the five-element example for $\mathbb{Z}_2 \times \mathbb{Z}_4$: the cyclic
subgroup $\langle (1, 2) \rangle$ of order $2$ has no generator in the five-element set
$\{(1, 1), (0, 1), (1, 0), (0, 2), (0, 0)\}$. -/
theorem not_compatibleSystem_zmod2_zmod4_five :
    ¬ IsCompatibleSystemForGroup (Multiplicative (ZMod 2 × ZMod 4))
      {Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (0, 1),
       Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 2),
       Multiplicative.ofAdd (0, 0)} := by
  intro h
  have h' := isCompatibleSystem_iff.mp (isCompatibleSystemForGroup_iff.mp h)
  set c : Z2xZ4 := Multiplicative.ofAdd ((1 : ZMod 2), (2 : ZMod 4))
  obtain ⟨g, ⟨hgS, hgeq⟩, _⟩ :=
    h'.2.2.1 (Subgroup.zpowers c) (Group.zpowers_mem_cyclicSubgroups c)
  rw [z2xz4_zpowers_eq_iff] at hgeq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgS
  rcases hgS with rfl | rfl | rfl | rfl | rfl <;> revert hgeq <;> decide

/-- Repaired example for $\mathbb{Z}_2 \times \mathbb{Z}_4$: adjoining $(1, 2)$ yields the
six-element compatible system of generators
$\{(1, 1), (0, 1), (1, 0), (0, 2), (1, 2), (0, 0)\}$. -/
theorem example_compatibleSystem_zmod2_zmod4 :
    IsCompatibleSystemForGroup (Multiplicative (ZMod 2 × ZMod 4))
      {Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (0, 1),
       Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 2),
       Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (0, 0)} := by
  rw [isCompatibleSystemForGroup_iff, isCompatibleSystem_iff]
  let S_list : List Z2xZ4 :=
    [Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (0, 1),
     Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 2),
     Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (0, 0)]
  have hmem_iff : ∀ g : Z2xZ4,
      g ∈ ({Multiplicative.ofAdd (1, 1), Multiplicative.ofAdd (0, 1),
            Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 2),
            Multiplicative.ofAdd (1, 2), Multiplicative.ofAdd (0, 0)} : Set Z2xZ4) ↔
        g ∈ S_list := fun g ↦ by simp [S_list]
  refine ⟨⟨⊥, Group.bot_mem_cyclicSubgroups _⟩,
    fun g _ ↦ Group.zpowers_mem_cyclicSubgroups g, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, rfl⟩ := exists_zpowers_eq hC
    have hex : ∀ x : Z2xZ4, ∃ g ∈ S_list,
        ∀ y : Z2xZ4, (∃ k : Fin 4, g ^ (k : ℕ) = y) ↔ (∃ k : Fin 4, x ^ (k : ℕ) = y) := by
      decide
    obtain ⟨g, hgL, hgeq⟩ := hex x
    refine ⟨g, ⟨(hmem_iff g).mpr hgL, (z2xz4_zpowers_eq_iff g x).mpr hgeq⟩, ?_⟩
    rintro g' ⟨hg'S, hg'eq⟩
    have hgg' : Subgroup.zpowers g' = Subgroup.zpowers g :=
      hg'eq.trans ((z2xz4_zpowers_eq_iff g x).mpr hgeq).symm
    rw [z2xz4_zpowers_eq_iff] at hgg'
    have hinj : ∀ a ∈ S_list, ∀ b ∈ S_list,
        (∀ y : Z2xZ4, (∃ k : Fin 4, a ^ (k : ℕ) = y) ↔ (∃ k : Fin 4, b ^ (k : ℕ) = y)) →
        a = b := by decide
    exact hinj g' ((hmem_iff g').mp hg'S) g hgL hgg'
  · intro g₁ hg₁ g₂ hg₂
    rw [z2xz4_card_zpowers, z2xz4_card_zpowers, z2xz4_card_inf_zpowers]
    have hcomp : ∀ a ∈ S_list, ∀ b ∈ S_list,
        a ^ ((Finset.univ.filter fun x : Z2xZ4 ↦ ∃ k : Fin 4, a ^ (k : ℕ) = x).card /
             (Finset.univ.filter fun x : Z2xZ4 ↦
               (∃ k : Fin 4, a ^ (k : ℕ) = x) ∧ (∃ k : Fin 4, b ^ (k : ℕ) = x)).card) =
        b ^ ((Finset.univ.filter fun x : Z2xZ4 ↦ ∃ k : Fin 4, b ^ (k : ℕ) = x).card /
             (Finset.univ.filter fun x : Z2xZ4 ↦
               (∃ k : Fin 4, a ^ (k : ℕ) = x) ∧ (∃ k : Fin 4, b ^ (k : ℕ) = x)).card) := by
      decide
    exact hcomp g₁ ((hmem_iff g₁).mp hg₁) g₂ ((hmem_iff g₂).mp hg₂)

end Papers.arxiv_2609_20516
