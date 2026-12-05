module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   Zhengchun Zhou, "When Do Subset Sums in Finite Abelian Groups Support $2$-Designs?",
   arXiv:2607.24426, https://arxiv.org/abs/2607.24426. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24426.SylowLocalization

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Prime-Power Exponent Obstruction for Subset-Sum $2$-Designs

This module formalizes Theorem 4.1, Propositions 4.5–4.6, and Lemma 4.7 of Liu, Tang, Fan, and
Zhou (`arXiv:2607.24426`), proving that if `2 ≤ k ≤ |G| - 1`, `exp(G) ∣ k`, and the cyclic poset
energy sum `∑_{C ≥ D} A_{|C|} R_C(x)` is constant on nontrivial cyclic subgroups `D ≤ CharGroup G`,
then every Sylow `p`-component `charSylowSubgroup G p` (`p ∣ exp(G)`) has prime exponent `p`.

## Main declarations

- `top_order_annihilation`: annihilation of `x_p` by `S[p^{α-1}]`, triviality on `S[p]`, and
  `R_L(x_p) = p - 1` for every order-`p` subgroup `L ≤ S[p]` when `exp(S) = p^α` with `α ≥ 2`.
- `torsion_le_mulPowPrime_and_four_dvd_card`: containment `S[p] ≤ S^p` and divisibility
  `p^2 ∣ |S[p]|` when `exp(S) = p^α` with `α ≥ 2`.
- `binomial_estimate`: Vandermonde lower bound
  `a (ℓ - 1) choose(N - 2, m - 1) < choose(aN - 2, am - 1)`.
- `sylow_exponent_eq_prime`: proof that `exp(Ĝ_p) = p` for every prime `p ∣ exp(G)`.

## Source correspondence

- `2-design_final.tex` (`arXiv:2607.24426`), Section 4:
  - Proposition `\label{prop:top-order-annihilation}`
    (Equation `\eqref{eq:line-generator-sum-new}`): `top_order_annihilation`.
  - Proposition `\label{prop:torsion-contained-in-pS}` (Equation `\eqref{eq:line-local-dichotomy}`):
    `torsion_le_mulPowPrime_and_four_dvd_card`.
  - Lemma `\label{lem:binomial-estimate}`: `binomial_estimate`.
  - Theorem `\label{thm:prime-local-obstruction}`: `sylow_exponent_eq_prime`.
-/

@[expose] public section

namespace Papers.arxiv_2607_24426

/-! ### Top-Order Annihilation, Torsion Inclusion, and Exponent Obstruction -/

section PrimeLocalObstruction

private lemma orderOf_subgroup_elem {H : Type*} [Group H] {K : Subgroup H} {x : H} (hx : x ∈ K) :
    orderOf (⟨x, hx⟩ : K) = orderOf x :=
  (orderOf_injective K.subtype Subtype.coe_injective (⟨x, hx⟩ : K)).symm

private lemma isCyclic_of_le {H : Type*} [Group H] {A B : Subgroup H}
    (hB : IsCyclic B) (hAB : A ≤ B) : IsCyclic A := by
  obtain ⟨⟨b, hbB⟩, hbgen⟩ := hB.exists_generator
  have hbA : IsCyclic (A.subgroupOf B) := by
    let _ : IsCyclic B := ⟨⟨⟨b, hbB⟩, hbgen⟩⟩
    exact Subgroup.isCyclic (A.subgroupOf B)
  obtain ⟨⟨a, haA⟩, hagen⟩ := hbA.exists_generator
  refine ⟨⟨⟨a.1, haA⟩, fun ⟨x, hxA⟩ ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hagen ⟨⟨x, hAB hxA⟩, hxA⟩
  exact ⟨k, Subtype.ext (congrArg (fun u : B ↦ (u : H)) (congrArg Subtype.val hk))⟩

private lemma coprime_natCard_of_le_sylow_primeCompl {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) {E M : Subgroup (CharGroup G)}
    (hE : E ≤ charSylowSubgroup G p) (hM : M ≤ charPrimeComplSubgroup G p) :
    Nat.Coprime (Nat.card E) (Nat.card M) := by
  have : Finite E := Subtype.finite
  have : Finite M := Subtype.finite
  have hEp : IsPGroup p E := fun ⟨η, hη⟩ ↦ by
    obtain ⟨b, hb⟩ := CommGroup.mem_primaryComponent.mp (hE hη)
    exact ⟨b, Subtype.ext hb⟩
  obtain ⟨r, hr⟩ := isPGroup_iff_card_dvd_pow.mp hEp
  refine Nat.Coprime.coprime_dvd_left hr (Nat.Coprime.pow_left r ?_)
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hpdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨μ, hμM⟩, hμ_ord⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  rw [orderOf_subgroup_elem hμM] at hμ_ord
  have hcop := mem_charPrimeComplSubgroup_iff.mp (hM hμM)
  rw [hμ_ord, Nat.coprime_self] at hcop
  exact hp.ne_one hcop

private lemma card_sup_mul_card_inf_comm {H : Type*} [CommGroup H] [Finite H]
    (A B : Subgroup H) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  classical
  have : Finite A := Subtype.finite
  have : Finite B := Subtype.finite
  have : Finite ↥(A ⊔ B) := Subtype.finite
  have : Finite ↥(A ⊓ B) := Subtype.finite
  have hiso := QuotientGroup.quotientInfEquivProdNormalQuotient A B
  have hcard1 : Nat.card (↥A ⧸ B.subgroupOf A) =
      Nat.card (↥(A ⊔ B) ⧸ B.subgroupOf (A ⊔ B)) :=
    Nat.card_congr hiso.toEquiv
  have hlagA := Subgroup.card_mul_index (B.subgroupOf A)
  have hlagB := Subgroup.card_mul_index (B.subgroupOf (A ⊔ B))
  have hcard_inf : Nat.card (B.subgroupOf A) = Nat.card ↥(A ⊓ B) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : B.subgroupOf A ↦ (⟨x.1.1, ⟨x.1.2, x.2⟩⟩ : ↥(A ⊓ B)))
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
       fun ⟨x, hxA, hxB⟩ ↦ ⟨⟨⟨x, hxA⟩, hxB⟩, rfl⟩⟩)
  have hcard_sub : Nat.card (B.subgroupOf (A ⊔ B)) = Nat.card B := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : B.subgroupOf (A ⊔ B) ↦ (⟨x.1.1, x.2⟩ : B))
      ⟨fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
       fun ⟨x, hxB⟩ ↦ ⟨⟨⟨x, Subgroup.mem_sup_right hxB⟩, hxB⟩, rfl⟩⟩)
  rw [Subgroup.index_eq_card, hcard_inf] at hlagA
  rw [Subgroup.index_eq_card, hcard_sub] at hlagB
  apply Nat.mul_left_cancel (Nat.card_pos : 0 < Nat.card (↥A ⧸ B.subgroupOf A))
  calc Nat.card (↥A ⧸ B.subgroupOf A) * (Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B))
      = Nat.card ↥(A ⊔ B) * (Nat.card ↥(A ⊓ B) * Nat.card (↥A ⧸ B.subgroupOf A)) := by ring
    _ = Nat.card ↥(A ⊔ B) * Nat.card A := by rw [hlagA]
    _ = (Nat.card B * Nat.card (↥(A ⊔ B) ⧸ B.subgroupOf (A ⊔ B))) * Nat.card A := by rw [hlagB]
    _ = (Nat.card B * Nat.card (↥A ⧸ B.subgroupOf A)) * Nat.card A := by rw [hcard1]
    _ = Nat.card (↥A ⧸ B.subgroupOf A) * (Nat.card A * Nat.card B) := by ring

private lemma exponent_charGroup_eq (G : Type*) [AddCommGroup G] [Finite G] :
    Monoid.exponent (CharGroup G) = Monoid.exponent (Multiplicative G) := by
  have he_pos : 0 < Monoid.exponent (Multiplicative G) :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative G)) :=
    { prim := ⟨Complex.exp (2 * Real.pi * Complex.I / Monoid.exponent (Multiplicative G)),
        Complex.isPrimitiveRoot_exp _ he_pos.ne'⟩
      cyc := by
        have : NeZero (Monoid.exponent (Multiplicative G)) := ⟨he_pos.ne'⟩
        refine isCyclic_of_injective_ringHom
          ((Units.coeHom ℂ).comp (rootsOfUnity (Monoid.exponent (Multiplicative G)) ℂ).subtype)
          (fun a b h ↦ Subtype.ext (Units.ext h)) }
  obtain ⟨eqv⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative G) ℂ
  exact Monoid.exponent_eq_of_mulEquiv eqv

private lemma sylow_prime_compl_setup {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) {x : G} {κ : ℂ}
    (he_dvd : Monoid.exponent (Multiplicative G) ∣ k)
    (hκ : GlobalEnergyConst G k x κ)
    {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hS_exp : Monoid.exponent (charSylowSubgroup G p) = p ^ α) :
    ∃ (γ₀ : charSylowSubgroup G p) (M : Subgroup (CharGroup G)) (κ_p : ℂ),
      orderOf γ₀ = p ^ α ∧
        p ^ α ∣ Monoid.exponent (Multiplicative G) ∧
        M ≤ charPrimeComplSubgroup G p ∧
        Nat.card M = Monoid.exponent (Multiplicative G) /
          p ^ (Monoid.exponent (Multiplicative G)).factorization p ∧
        (Monoid.exponent (Multiplicative G) /
          p ^ (Monoid.exponent (Multiplicative G)).factorization p) * p ^ α =
          Monoid.exponent (Multiplicative G) ∧
        κ_p ≠ 0 ∧
        ∀ [DecidablePred (· ≤ charSylowSubgroup G p)]
          (D : Subgroup (CharGroup G)), D ≠ ⊥ → IsCyclic D → D ≤ charSylowSubgroup G p →
          ∑ E ∈ (cyclicSubgroupsContaining D).filter (fun E ↦ E ≤ charSylowSubgroup G p),
              designCoeffA (Fintype.card G) k
                ((Monoid.exponent (Multiplicative G) /
                  p ^ (Monoid.exponent (Multiplicative G)).factorization p) * Nat.card E) *
                ramanujanSum E (primaryPart G p x) = κ_p := by
  set S := charSylowSubgroup G p
  have hS_fin : Finite S := Subtype.finite
  set e : ℕ := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hexp_char : Monoid.exponent (CharGroup G) = e := exponent_charGroup_eq G
  obtain ⟨η_max, hη_max⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite : Monoid.ExponentExists (CharGroup G))
  rw [hexp_char] at hη_max
  obtain ⟨γ₀, hγ₀⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite : Monoid.ExponentExists S)
  rw [hS_exp] at hγ₀
  have hpa_dvd_e : p ^ α ∣ e := by
    rw [← hγ₀, orderOf_subgroup_elem γ₀.2, ← hexp_char]
    exact Monoid.order_dvd_exponent γ₀.1
  have hpe : p ∣ e := dvd_trans (dvd_pow_self p (by omega)) hpa_dvd_e
  let M : Subgroup (CharGroup G) := Subgroup.zpowers (η_max ^ (p ^ (e.factorization p)))
  have hM_card : Nat.card M = e / p ^ (e.factorization p) := by
    rw [Nat.card_zpowers, orderOf_pow' η_max (pow_ne_zero _ hp.ne_zero), hη_max,
      Nat.gcd_eq_right (Nat.ordProj_dvd e p)]
  have hM_le : M ≤ charPrimeComplSubgroup G p := by
    rw [Subgroup.zpowers_le, mem_charPrimeComplSubgroup_iff,
      orderOf_pow' η_max (pow_ne_zero _ hp.ne_zero), hη_max,
      Nat.gcd_eq_right (Nat.ordProj_dvd e p)]
    exact (Nat.coprime_ordCompl hp he_pos.ne').symm
  have hpa_eq_exp : p ^ (e.factorization p) = p ^ α := by
    apply le_antisymm _ (pow_le_pow_right₀ hp.one_lt.le
      ((hp.pow_dvd_iff_le_factorization he_pos.ne').mp hpa_dvd_e))
    let ψ₀ : CharGroup G := η_max ^ (e / p ^ (e.factorization p))
    have hψ₀_ord : orderOf ψ₀ = p ^ (e.factorization p) := by
      have hdiv_ne : e / p ^ (e.factorization p) ≠ 0 := (Nat.ordCompl_pos p he_pos.ne').ne'
      rw [orderOf_pow' η_max hdiv_ne, hη_max, Nat.gcd_eq_right (Nat.ordCompl_dvd e p)]
      exact Nat.div_div_self (Nat.ordProj_dvd e p) he_pos.ne'
    have hψ₀_mem : ψ₀ ∈ S := CommGroup.mem_primaryComponent.mpr
      ⟨e.factorization p, by rw [← hψ₀_ord, pow_orderOf_eq_one]⟩
    have hdvd_S : orderOf (⟨ψ₀, hψ₀_mem⟩ : S) ∣ p ^ α := by
      rw [← hS_exp]
      exact Monoid.order_dvd_exponent (⟨ψ₀, hψ₀_mem⟩ : S)
    rw [orderOf_subgroup_elem hψ₀_mem, hψ₀_ord] at hdvd_S
    exact Nat.le_of_dvd (pow_pos hp.pos α) hdvd_S
  have he_eq : (e / p ^ (e.factorization p)) * p ^ α = e := by
    rw [← hpa_eq_exp, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  obtain ⟨hRM_ne, hκ_ne, hloc⟩ :=
    sylow_localization hk2 hkn he_dvd hκ hp hpe hM_le (Subgroup.isCyclic_zpowers _) hM_card
  exact ⟨γ₀, M, κ / ramanujanSum M (primeComplPart G p x), hγ₀, hpa_dvd_e, hM_le, hM_card,
    he_eq, div_ne_zero hκ_ne hRM_ne,
    fun D hD_ne hD_cyc hD_le ↦ by convert hloc D hD_ne hD_cyc hD_le⟩

/-- Proposition 4.5 (`prop:top-order-annihilation`): if `exp(S) = p^α` with `α ≥ 2`, then
`x_p ∈ (S[p^{α-1}])^⊥`, so `η(x_p) = 1` for every `η ∈ S[p]` and `R_L(x_p) = p - 1` for every
order-`p` subgroup `L ≤ S[p]`. -/
theorem top_order_annihilation {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) {x : G} {κ : ℂ}
    (he_dvd : Monoid.exponent (Multiplicative G) ∣ k)
    (hκ : GlobalEnergyConst G k x κ)
    {p α : ℕ} (hp : p.Prime) (hα : 2 ≤ α)
    (hS_exp : Monoid.exponent (charSylowSubgroup G p) = p ^ α) :
    (∀ η ∈ mulTorsionSubgroup (charSylowSubgroup G p) (p ^ (α - 1)),
        charVal η.1 (primaryPart G p x) = 1) ∧
      (∀ η ∈ mulTorsionSubgroup (charSylowSubgroup G p) p,
        charVal η.1 (primaryPart G p x) = 1) ∧
      (∀ L : Subgroup (CharGroup G), L ≤ charSylowSubgroup G p → Nat.card L = p →
        ramanujanSum L (primaryPart G p x) = (p : ℂ) - 1) := by
  classical
  set S := charSylowSubgroup G p
  have hS_fin : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  set e : ℕ := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨γ₀, _, κ_p, hγ₀, hpa_dvd_e, _, _, he_eq, hκp_ne, hloc⟩ :=
    sylow_prime_compl_setup hk2 hkn he_dvd hκ hp (by omega : 1 ≤ α) hS_exp
  set d : ℕ := e / p ^ (e.factorization p)
  change d * p ^ α = e at he_eq
  have hd_pos : 0 < d := Nat.ordCompl_pos p he_pos.ne'
  have hAe_ne : designCoeffA (Fintype.card G) k e ≠ 0 := by
    have he_gt1 : 1 < e := by
      have := Nat.one_lt_pow (by omega : α ≠ 0) hp.one_lt
      exact lt_of_lt_of_le this (Nat.le_of_dvd he_pos hpa_dvd_e)
    have he_n : e ∣ Fintype.card G := by
      rw [← Fintype.card_multiplicative]
      exact Group.exponent_dvd_card
    exact designCoeffA_ne_zero he_gt1 he_dvd he_n hk2 hkn
  let 𝒞 : Finset (Subgroup (CharGroup G)) :=
    (Finset.univ : Finset (Subgroup (CharGroup G))).filter
      (fun C ↦ IsCyclic C ∧ C ≤ S ∧ Nat.card C = p ^ α)
  have htop_val : ∀ C ∈ 𝒞,
      ramanujanSum C (primaryPart G p x) = κ_p / designCoeffA (Fintype.card G) k e := by
    intro C hC
    obtain ⟨hC_cyc, hC_le, hC_card⟩ := (Finset.mem_filter.mp hC).2
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.card_bot] at hC_card
      have := Nat.one_lt_pow (by omega : α ≠ 0) hp.one_lt
      omega
    have hfilt : (cyclicSubgroupsContaining C).filter (fun E ↦ E ≤ S) = {C} := by
      ext E
      rw [Finset.mem_filter, mem_cyclicSubgroupsContaining_iff, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hE_cyc, hCE⟩, hE_le⟩ ↦ ?_,
        fun h ↦ by subst h; exact ⟨⟨hC_cyc, le_rfl⟩, hC_le⟩⟩
      have hE_fin : Finite E := Subtype.finite
      refine (Subgroup.eq_of_le_of_card_ge hCE ?_).symm
      rw [hC_card]
      obtain ⟨γ, hγ⟩ := E.isCyclic_iff_exists_zpowers_eq.mp hE_cyc
      rw [← hγ, Nat.card_zpowers]
      have hγ_mem : γ ∈ S := hE_le (by rw [← hγ]; exact Subgroup.mem_zpowers γ)
      have hdvd : orderOf (⟨γ, hγ_mem⟩ : S) ∣ p ^ α := by
        rw [← hS_exp]
        exact Monoid.order_dvd_exponent (⟨γ, hγ_mem⟩ : S)
      rw [orderOf_subgroup_elem hγ_mem] at hdvd
      exact Nat.le_of_dvd (pow_pos hp.pos α) hdvd
    have hC_eq := hloc C hC_ne hC_cyc hC_le
    rw [hfilt, Finset.sum_singleton, hC_card, he_eq] at hC_eq
    exact eq_div_of_mul_eq hAe_ne ((mul_comm _ _).trans hC_eq)
  have htop_sum_ne :
      ∑ η ∈ Finset.univ.filter (fun η : S ↦ orderOf η = p ^ α),
        charVal η.1 (-primaryPart G p x) ≠ 0 := by
    have hmaps : ∀ η ∈ Finset.univ.filter (fun η : S ↦ orderOf η = p ^ α),
        Subgroup.zpowers η.1 ∈ 𝒞 := by
      intro η hη
      have hord : orderOf η.1 = p ^ α := by
        rw [← orderOf_subgroup_elem η.2]
        exact (Finset.mem_filter.mp hη).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Subgroup.isCyclic_zpowers η.1,
        Subgroup.zpowers_le.mpr η.2, by rw [Nat.card_zpowers, hord]⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun η : S ↦ charVal η.1 (-primaryPart G p x))]
    have hfib : ∀ C ∈ 𝒞,
        (∑ η ∈ (Finset.univ.filter (fun η : S ↦ orderOf η = p ^ α)).filter
          (fun η : S ↦ Subgroup.zpowers η.1 = C), charVal η.1 (-primaryPart G p x)) =
          ramanujanSum C (primaryPart G p x) := by
      intro C hC
      obtain ⟨_, hC_le, hC_card⟩ := (Finset.mem_filter.mp hC).2
      rw [ramanujanSum_def]
      refine Finset.sum_bij (fun η _ ↦ η.1) (fun η hη ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun χ hχ ↦ ?_) (fun _ _ ↦ rfl)
      · exact mem_cyclicGenerators_iff.mpr (Finset.mem_filter.mp hη).2
      · have hχ_gen := mem_cyclicGenerators_iff.mp hχ
        have hχ_mem : χ ∈ S := hC_le (mem_of_mem_cyclicGenerators hχ)
        have hχ_ord : orderOf (⟨χ, hχ_mem⟩ : S) = p ^ α := by
          rw [orderOf_subgroup_elem hχ_mem, ← Nat.card_zpowers, hχ_gen, hC_card]
        exact ⟨⟨χ, hχ_mem⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ_ord⟩, hχ_gen⟩, rfl⟩
    have hfib_congr :
        (∑ C ∈ 𝒞,
          ∑ η ∈ (Finset.univ.filter (fun η : S ↦ orderOf η = p ^ α)).filter
            (fun η : S ↦ Subgroup.zpowers η.1 = C), charVal η.1 (-primaryPart G p x)) =
        ∑ C ∈ 𝒞, ramanujanSum C (primaryPart G p x) :=
      Finset.sum_congr rfl hfib
    rw [hfib_congr]
    have hconst_sum : ∑ C ∈ 𝒞, ramanujanSum C (primaryPart G p x) =
        (𝒞.card : ℂ) * (κ_p / designCoeffA (Fintype.card G) k e) := by
      rw [Finset.sum_congr rfl htop_val, Finset.sum_const, nsmul_eq_mul]
    rw [hconst_sum]
    have h𝒞_nonempty : 𝒞.Nonempty := by
      refine ⟨Subgroup.zpowers γ₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subgroup.isCyclic_zpowers _, Subgroup.zpowers_le.mpr γ₀.2, ?_⟩⟩
      rw [Nat.card_zpowers, ← orderOf_subgroup_elem γ₀.2, hγ₀]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr h𝒞_nonempty).ne')
      (div_ne_zero hκp_ne hAe_ne)
  have hS_orth : ∑ η : S, charVal η.1 (-primaryPart G p x) =
      if -primaryPart G p x ∈ charAnnihilator S then (Fintype.card S : ℂ) else 0 :=
    sum_charVal_subgroup S (-primaryPart G p x)
  have hpart : (Finset.univ : Finset S) =
      Finset.univ.filter (fun η : S ↦ orderOf η = p ^ α) ∪
        Finset.univ.filter (fun η : S ↦ η ∈ mulTorsionSubgroup S (p ^ (α - 1))) := by
    ext η
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      mem_mulTorsionSubgroup_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    have hdvd : orderOf η ∣ p ^ α := by
      rw [← hS_exp]
      exact Monoid.order_dvd_exponent η
    obtain ⟨t, ht_le, ht⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    by_cases hta : t = α
    · exact Or.inl (ht.trans (by rw [hta]))
    · refine Or.inr (orderOf_dvd_iff_pow_eq_one.mp ?_)
      rw [ht]
      exact pow_dvd_pow p (by omega)
  have hdisj_part : Disjoint (Finset.univ.filter (fun η : S ↦ orderOf η = p ^ α))
      (Finset.univ.filter (fun η : S ↦ η ∈ mulTorsionSubgroup S (p ^ (α - 1)))) := by
    rw [Finset.disjoint_filter]
    intro η _ hord htor
    rw [mem_mulTorsionSubgroup_iff, ← orderOf_dvd_iff_pow_eq_one, hord] at htor
    have hle := Nat.pow_le_pow_iff_right hp.one_lt |>.mp (Nat.le_of_dvd (pow_pos hp.pos _) htor)
    omega
  rw [hpart, Finset.sum_union hdisj_part] at hS_orth
  have htor_sum_ne :
      ∑ η ∈ Finset.univ.filter (fun η : S ↦ η ∈ mulTorsionSubgroup S (p ^ (α - 1))),
        charVal η.1 (-primaryPart G p x) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hS_orth
    split_ifs at hS_orth with hmem
    · have hkill_all : ∀ η : S, charVal η.1 (-primaryPart G p x) = 1 := fun η ↦ hmem η.1 η.2
      have htor_val :
          ∑ η ∈ Finset.univ.filter (fun η : S ↦ η ∈ mulTorsionSubgroup S (p ^ (α - 1))),
            charVal η.1 (-primaryPart G p x) =
          ((Finset.univ.filter (fun η : S ↦ η ∈ mulTorsionSubgroup S (p ^ (α - 1)))).card : ℂ) := by
        simp [hkill_all]
      rw [htor_val, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
      exact h0 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    · exact htop_sum_ne hS_orth
  have hH_orth : ∀ η ∈ mulTorsionSubgroup S (p ^ (α - 1)),
      charVal η.1 (primaryPart G p x) = 1 := by
    let H : Subgroup (CharGroup G) := (mulTorsionSubgroup S (p ^ (α - 1))).map S.subtype
    have hH_sum : ∑ φ : H, charVal φ.1 (-primaryPart G p x) =
        ∑ η ∈ Finset.univ.filter (fun η : S ↦ η ∈ mulTorsionSubgroup S (p ^ (α - 1))),
          charVal η.1 (-primaryPart G p x) := by
      refine Finset.sum_bij (fun φ _ ↦ (⟨φ.1, (Subgroup.mem_map.mp φ.2).choose_spec.2 ▸
          (Subgroup.mem_map.mp φ.2).choose.2⟩ : S))
        (fun φ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun η hη ↦ ⟨⟨η.1, ⟨η, (Finset.mem_filter.mp hη).2, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
      obtain ⟨y, hy, hy_eq⟩ := Subgroup.mem_map.mp φ.2
      have hy_sub : (⟨φ.1, hy_eq ▸ y.2⟩ : S) = y := Subtype.ext hy_eq.symm
      rw [hy_sub]
      exact hy
    have hH_sub := sum_charVal_subgroup H (-primaryPart G p x)
    rw [hH_sum] at hH_sub
    split_ifs at hH_sub with hmem
    · intro η hη
      have h1 := hmem η.1 ⟨η, hη, rfl⟩
      rw [charVal_neg, inv_eq_one] at h1
      exact h1
    · exact absurd hH_sub htor_sum_ne
  have hSp_kill : ∀ η ∈ mulTorsionSubgroup S p, charVal η.1 (primaryPart G p x) = 1 := by
    intro η hη
    refine hH_orth η (mem_mulTorsionSubgroup_iff.mpr ?_)
    obtain ⟨m, hm⟩ := pow_dvd_pow p (show 1 ≤ α - 1 by omega)
    rw [pow_one] at hm
    rw [hm, pow_mul, mem_mulTorsionSubgroup_iff.mp hη, one_pow]
  refine ⟨hH_orth, hSp_kill, fun L hL_le hL_card ↦ ?_⟩
  have hL_fin : Finite L := Subtype.finite
  have hL_ann : primaryPart G p x ∈ charAnnihilator L := by
    intro χ hχL
    have hχ_ord_dvd : orderOf (⟨χ, hχL⟩ : L) ∣ p := by
      rw [← hL_card]
      exact orderOf_dvd_natCard (x := (⟨χ, hχL⟩ : L))
    have hχ_mem : (⟨χ, hL_le hχL⟩ : S) ∈ mulTorsionSubgroup S p := by
      rw [mem_mulTorsionSubgroup_iff]
      have hpow : (⟨χ, hχL⟩ : L) ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hχ_ord_dvd
      have hval := congrArg Subtype.val hpow
      exact Subtype.ext hval
    exact hSp_kill ⟨χ, hL_le hχL⟩ hχ_mem
  rw [ramanujanSum_of_prime_card hp hL_card, ite_eq_left_iff.mpr (fun h ↦ absurd hL_ann h)]

/-- Proposition 4.6 (`prop:torsion-contained-in-pS`): if `exp(S) = p^α` with `α ≥ 2`, then
`S[p] ≤ S^p` and `p^2 ∣ |S[p]|`. -/
theorem torsion_le_mulPowPrime_and_four_dvd_card {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) {x : G} {κ : ℂ}
    (he_dvd : Monoid.exponent (Multiplicative G) ∣ k)
    (hκ : GlobalEnergyConst G k x κ)
    {p α : ℕ} (hp : p.Prime) (hα : 2 ≤ α)
    (hS_exp : Monoid.exponent (charSylowSubgroup G p) = p ^ α) :
    mulTorsionSubgroup (charSylowSubgroup G p) p ≤
        mulPowPrimeSubgroup (charSylowSubgroup G p) p ∧
      p ^ 2 ∣ Nat.card (mulTorsionSubgroup (charSylowSubgroup G p) p) := by
  classical
  set S := charSylowSubgroup G p
  have hS_fin : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  set e : ℕ := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨γ₀, _, κ_p, hγ₀, hpa_dvd_e, _, _, _, hκp_ne, hloc⟩ :=
    sylow_prime_compl_setup hk2 hkn he_dvd hκ hp (by omega : 1 ≤ α) hS_exp
  set d : ℕ := e / p ^ (e.factorization p)
  have hd_pos : 0 < d := Nat.ordCompl_pos p he_pos.ne'
  obtain ⟨_, _, hR_line⟩ := top_order_annihilation hk2 hkn he_dvd hκ hp hα hS_exp
  set ℓ : ℕ := Nat.card (mulTorsionSubgroup S p) / p
  have hline_eq : ∀ η : S, η ∈ mulTorsionSubgroup S p → η ≠ 1 →
      designCoeffA (Fintype.card G) k (d * p) * ((p : ℂ) - 1) =
        if Subgroup.zpowers η ≤ mulPowPrimeSubgroup S p then
          (1 - (ℓ : ℂ)) * κ_p
        else κ_p := by
    intro η hη_tor hη_ne
    have hη_ord : orderOf η = p := by
      have hdvd := orderOf_dvd_of_pow_eq_one (mem_mulTorsionSubgroup_iff.mp hη_tor)
      exact ((hp.dvd_iff_eq (mt orderOf_eq_one_iff.mp hη_ne)).mp hdvd).symm
    let L : Subgroup (CharGroup G) := Subgroup.zpowers η.1
    have hL_card : Nat.card L = p := by
      rw [Nat.card_zpowers, ← orderOf_subgroup_elem η.2, hη_ord]
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.card_bot] at hL_card
      exact hp.ne_one hL_card.symm
    have hL_le : L ≤ S := Subgroup.zpowers_le.mpr η.2
    have hwt := local_weight_identity hp hloc hL_ne (Subgroup.isCyclic_zpowers η.1) hL_le
    have hsub_eq : L.subgroupOf S = Subgroup.zpowers η := by
      ext z
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff, Subtype.ext_iff,
        SubgroupClass.coe_zpow, L]
    rw [hL_card, hR_line L hL_le hL_card, hsub_eq] at hwt
    exact hwt
  let η₀ : S := γ₀ ^ (p ^ (α - 1))
  have hη₀_ord : orderOf η₀ = p := by
    dsimp only [η₀]
    have hdiv_dvd : p ^ (α - 1) ∣ p ^ α := pow_dvd_pow p (by omega)
    rw [orderOf_pow' γ₀ (pow_ne_zero _ hp.ne_zero), hγ₀, Nat.gcd_eq_right hdiv_dvd,
      Nat.pow_div (by omega : α - 1 ≤ α) hp.pos, show α - (α - 1) = 1 by omega, pow_one]
  have hη₀_ne : η₀ ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hη₀_ord, h1, orderOf_one])
  have hη₀_tor : η₀ ∈ mulTorsionSubgroup S p :=
    mem_mulTorsionSubgroup_iff.mpr (by rw [← hη₀_ord, pow_orderOf_eq_one])
  have hη₀_pow : Subgroup.zpowers η₀ ≤ mulPowPrimeSubgroup S p := by
    rw [Subgroup.zpowers_le]
    refine mem_mulPowPrimeSubgroup_iff.mpr ⟨γ₀ ^ (p ^ (α - 2)), ?_⟩
    dsimp only [η₀]
    rw [← pow_mul, ← pow_succ, show α - 2 + 1 = α - 1 by omega]
  have hval0 := hline_eq η₀ hη₀_tor hη₀_ne
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hη₀_pow h)] at hval0
  have htor_le : mulTorsionSubgroup S p ≤ mulPowPrimeSubgroup S p := by
    intro η hη_tor
    by_cases hη_ne : η = 1
    · rw [hη_ne]; exact (mulPowPrimeSubgroup S p).one_mem
    · have hval := hline_eq η hη_tor hη_ne
      by_contra hnot
      have hnot_zp : ¬ Subgroup.zpowers η ≤ mulPowPrimeSubgroup S p :=
        fun hle ↦ hnot (hle (Subgroup.mem_zpowers η))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_zp)] at hval
      have hdiff : (ℓ : ℂ) * κ_p = 0 := by
        have h1 : (1 - (ℓ : ℂ)) * κ_p = κ_p := hval0.symm.trans hval
        linear_combination -h1
      have htor_fin : Finite (mulTorsionSubgroup S p) := Subtype.finite
      have hp_dvd_tor : p ∣ Nat.card (mulTorsionSubgroup S p) := by
        calc p = orderOf (⟨η₀, hη₀_tor⟩ : mulTorsionSubgroup S p) := by
              rw [orderOf_subgroup_elem hη₀_tor, hη₀_ord]
          _ ∣ Nat.card (mulTorsionSubgroup S p) := orderOf_dvd_natCard _
      have hℓ_pos : 0 < ℓ := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hp_dvd_tor) hp.pos
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hℓ_pos.ne') hκp_ne hdiff
  refine ⟨htor_le, ?_⟩
  have htor_fin : Finite (mulTorsionSubgroup S p) := Subtype.finite
  have hSp : IsPGroup p S := CommGroup.primaryComponent.isPGroup
  have htor_p : IsPGroup p (mulTorsionSubgroup S p) := fun ⟨x, hx⟩ ↦ by
    obtain ⟨m, hm⟩ := hSp x
    exact ⟨m, Subtype.ext hm⟩
  obtain ⟨r_ex, hr_ex⟩ := isPGroup_iff_card_dvd_pow.mp htor_p
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp hr_ex
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    have hsub : Subsingleton (mulTorsionSubgroup S p) := (Nat.card_eq_one_iff_unique.mp hr).1
    exact hη₀_ne (congrArg Subtype.val
      (Subsingleton.elim (⟨η₀, hη₀_tor⟩ : mulTorsionSubgroup S p) 1))
  by_contra hnot_p2
  have hr1 : r = 1 := by
    by_contra hne1
    apply hnot_p2
    rw [hr]
    exact pow_dvd_pow p (by omega)
  have hcard_tor : Nat.card (mulTorsionSubgroup S p) = p := by rw [hr, hr1, pow_one]
  have hℓ1 : ℓ = 1 := by
    dsimp only [ℓ]
    rw [hcard_tor, Nat.div_self hp.pos]
  rw [hℓ1, Nat.cast_one, sub_self, zero_mul] at hval0
  have hdp_pos : 2 ≤ d * p := by
    have := hp.two_le
    nlinarith
  have hdp_e : d * p ∣ e := by
    dsimp only [d]
    have h1 : p ^ 1 ∣ p ^ (e.factorization p) := pow_dvd_pow p (by
      have := (hp.pow_dvd_iff_le_factorization he_pos.ne').mp hpa_dvd_e
      omega)
    rw [pow_one] at h1
    calc d * p ∣ d * p ^ (e.factorization p) := Nat.mul_dvd_mul_left d h1
      _ = e := by rw [mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  have hdp_n : d * p ∣ Fintype.card G := by
    rw [← Fintype.card_multiplicative]
    exact dvd_trans hdp_e Group.exponent_dvd_card
  have hAdp_ne : designCoeffA (Fintype.card G) k (d * p) ≠ 0 :=
    designCoeffA_ne_zero hdp_pos (dvd_trans hdp_e he_dvd) hdp_n hk2 hkn
  have hp1_ne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
  exact mul_ne_zero hAdp_ne hp1_ne hval0

/-- Lemma 4.7 (`lem:binomial-estimate`): for `a ≥ 2`, `ℓ ≥ 2`, `N ≥ ℓ^2`, and `1 ≤ m ≤ N - 1`,
`a * (ℓ - 1) * choose(N - 2, m - 1) < choose(a * N - 2, a * m - 1)`. -/
theorem binomial_estimate {a ℓ N m : ℕ} (ha : 2 ≤ a) (hℓ : 2 ≤ ℓ) (hN : ℓ ^ 2 ≤ N)
    (hm1 : 1 ≤ m) (hmN : m ≤ N - 1) :
    a * (ℓ - 1) * (N - 2).choose (m - 1) < (a * N - 2).choose (a * m - 1) := by
  have hN4 : 4 ≤ N := by nlinarith
  have hvand := Nat.add_choose_eq (N - 2) ((a - 1) * N) (a * m - 1)
  have hsum_eq : (N - 2) + (a - 1) * N = a * N - 2 := by
    have hmul : (a - 1) * N + N = a * N := by
      have : a = (a - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ a)).symm
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  rw [hsum_eq] at hvand
  have hmem : (m - 1, (a - 1) * m) ∈ Finset.antidiagonal (a * m - 1) := by
    rw [Finset.mem_antidiagonal]
    have hmul : (a - 1) * m + m = a * m := by
      have : a = (a - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ a)).symm
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  have hle_choose : (N - 2).choose (m - 1) * ((a - 1) * N).choose ((a - 1) * m) ≤
      (a * N - 2).choose (a * m - 1) := by
    rw [hvand]
    exact Finset.single_le_sum
      (f := fun ij : ℕ × ℕ ↦ (N - 2).choose ij.1 * ((a - 1) * N).choose ij.2)
      (fun _ _ ↦ Nat.zero_le _) hmem
  have h1_le : 1 ≤ (a - 1) * m := by
    have : 1 ≤ a - 1 := by omega
    exact Nat.mul_pos this hm1
  have h_le_sub : (a - 1) * m ≤ (a - 1) * N - 1 := by
    have : (a - 1) * m + (a - 1) ≤ (a - 1) * N := by
      have : m + 1 ≤ N := by omega
      exact Nat.mul_le_mul_left (a - 1) this
    omega
  have hchoose_ge : (a - 1) * N ≤ ((a - 1) * N).choose ((a - 1) * m) := by
    have h1 : ∀ u v : ℕ, 1 ≤ v → v ≤ u - 1 → u ≤ u.choose v := by
      intro u
      induction u with
      | zero => intro v hv1 hv2; omega
      | succ u ih =>
        intro v hv1 hv2
        rcases eq_or_lt_of_le hv1 with rfl | hv_gt1
        · simp
        · rcases eq_or_lt_of_le hv2 with rfl | hv_lt
          · simp
          · have hv_eq : (v - 1).succ = v := Nat.sub_add_cancel hv1
            have hrec := Nat.choose_succ_succ u (v - 1)
            rw [hv_eq] at hrec
            rw [hrec]
            have hih := ih v hv1 (by omega)
            have hpos : 0 < u.choose (v - 1) := Nat.choose_pos (by omega)
            omega
    exact h1 ((a - 1) * N) ((a - 1) * m) h1_le h_le_sub
  have hstrict_lin : a * (ℓ - 1) < (a - 1) * N := by
    have h1 : a * (ℓ - 1) < (a - 1) * ℓ ^ 2 := by
      have hℓ2 : 4 ≤ ℓ ^ 2 := by nlinarith
      have hℓ_le : ℓ ≤ ℓ ^ 2 := by nlinarith
      have ha1 : 1 ≤ a - 1 := by omega
      have hmul_le : 1 * ℓ ^ 2 ≤ (a - 1) * ℓ ^ 2 := Nat.mul_le_mul_right _ ha1
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ a), Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left (a - 1) hN)
  have hbase_pos : 0 < (N - 2).choose (m - 1) := Nat.choose_pos (by omega)
  calc a * (ℓ - 1) * (N - 2).choose (m - 1)
      < (a - 1) * N * (N - 2).choose (m - 1) :=
        Nat.mul_lt_mul_of_pos_right hstrict_lin hbase_pos
    _ = (N - 2).choose (m - 1) * ((a - 1) * N) := mul_comm _ _
    _ ≤ (N - 2).choose (m - 1) * ((a - 1) * N).choose ((a - 1) * m) :=
        Nat.mul_le_mul_left _ hchoose_ge
    _ ≤ (a * N - 2).choose (a * m - 1) := hle_choose

/-- Theorem 4.1 (`thm:prime-local-obstruction`): if `2 ≤ k ≤ |G| - 1`, `exp(G) ∣ k`, and
`GlobalEnergyConst G k x κ`, then for every prime `p ∣ exp(G)`, the Sylow `p`-component
`charSylowSubgroup G p` has prime exponent `p`. -/
theorem sylow_exponent_eq_prime {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) {x : G} {κ : ℂ}
    (he_dvd : Monoid.exponent (Multiplicative G) ∣ k)
    (hκ : GlobalEnergyConst G k x κ)
    {p : ℕ} (hp : p.Prime) (hpe : p ∣ Monoid.exponent (Multiplicative G)) :
    Monoid.exponent (charSylowSubgroup G p) = p := by
  classical
  set S := charSylowSubgroup G p
  have hS_fin : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  have hSp : IsPGroup p S := CommGroup.primaryComponent.isPGroup
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨α, hS_exp⟩ := (isPGroup_iff_exponent_eq_pow (G := S)).mp hSp
  have hα_pos : 1 ≤ α := by
    by_contra h0
    have hα0 : α = 0 := by omega
    rw [hα0, pow_zero] at hS_exp
    have hsub : Subsingleton S := Monoid.exp_eq_one_iff.mp hS_exp
    set e : ℕ := Monoid.exponent (Multiplicative G)
    have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    have hexp_char : Monoid.exponent (CharGroup G) = e := exponent_charGroup_eq G
    obtain ⟨η_max, hη_max⟩ := Monoid.exists_orderOf_eq_exponent
      (Monoid.ExponentExists.of_finite : Monoid.ExponentExists (CharGroup G))
    rw [hexp_char] at hη_max
    let ψ : CharGroup G := η_max ^ (e / p)
    have hψ_ord : orderOf ψ = p := by
      have hdiv_ne : e / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd he_pos hpe) hp.pos).ne'
      rw [orderOf_pow' η_max hdiv_ne, hη_max, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpe),
        Nat.div_div_self hpe he_pos.ne']
    have hψ_mem : ψ ∈ S := CommGroup.mem_primaryComponent.mpr
      ⟨1, by rw [pow_one, ← hψ_ord, pow_orderOf_eq_one]⟩
    have hψ1 : (⟨ψ, hψ_mem⟩ : S) = 1 := Subsingleton.elim _ _
    have hψ_eq1 : ψ = 1 := Subtype.mk.inj hψ1
    rw [hψ_eq1, orderOf_one] at hψ_ord
    exact hp.ne_one hψ_ord.symm
  by_contra hne_p
  have hα2 : 2 ≤ α := by
    by_contra hlt2
    have hα1 : α = 1 := by omega
    rw [hα1, pow_one] at hS_exp
    exact hne_p hS_exp
  obtain ⟨htor_le, hp2_dvd⟩ :=
    torsion_le_mulPowPrime_and_four_dvd_card hk2 hkn he_dvd hκ hp hα2 hS_exp
  change mulTorsionSubgroup S p ≤ mulPowPrimeSubgroup S p at htor_le
  change p ^ 2 ∣ Nat.card (mulTorsionSubgroup S p) at hp2_dvd
  set e : ℕ := Monoid.exponent (Multiplicative G)
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  obtain ⟨γ₀, M, κ_p, hγ₀, _, hM_le, hM_card, he_eq, hκp_ne, hloc⟩ :=
    sylow_prime_compl_setup hk2 hkn he_dvd hκ hp hα_pos hS_exp
  set d : ℕ := e / p ^ (e.factorization p)
  change d * p ^ α = e at he_eq
  have hd_pos : 0 < d := Nat.ordCompl_pos p he_pos.ne'
  obtain ⟨_, _, hR_line⟩ := top_order_annihilation hk2 hkn he_dvd hκ hp hα2 hS_exp
  set ℓ : ℕ := Nat.card (mulTorsionSubgroup S p) / p
  have htor_eq_p_ell : Nat.card (mulTorsionSubgroup S p) = p * ℓ :=
    (Nat.mul_div_cancel' (dvd_trans (by rw [sq]; exact dvd_mul_left p p) hp2_dvd)).symm
  have hℓ_ge_p : p ≤ ℓ := by
    have : p * p ≤ p * ℓ := by
      rw [← htor_eq_p_ell, ← sq]
      exact Nat.le_of_dvd Nat.card_pos hp2_dvd
    exact Nat.le_of_mul_le_mul_left this hp.pos
  have hℓ2 : 2 ≤ ℓ := le_trans hp.two_le hℓ_ge_p
  set a : ℕ := p ^ (α - 1)
  have ha2 : 2 ≤ a := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (α - 1) := pow_le_pow_right₀ hp.one_lt.le (by omega)
  have hpa_eq_ap : p ^ α = a * p := by
    dsimp only [a]
    rw [← pow_succ, show α - 1 + 1 = α by omega]
  set n : ℕ := Fintype.card G
  set N : ℕ := n / e
  set m : ℕ := k / e
  have he_dvd_n : e ∣ n := by
    dsimp only [n, e]
    rw [← Fintype.card_multiplicative]
    exact Group.exponent_dvd_card
  have hN_card : N ≥ ℓ ^ 2 := by
    let Kp : Subgroup S := Subgroup.zpowers (γ₀ ^ p)
    have hKp_card : Nat.card Kp = a := by
      rw [Nat.card_zpowers, orderOf_pow' γ₀ hp.ne_zero, hγ₀,
        Nat.gcd_eq_right (dvd_pow_self p (by omega)), hpa_eq_ap,
        Nat.mul_div_cancel _ hp.pos]
    have hKp_le : Kp ≤ mulPowPrimeSubgroup S p :=
      Subgroup.zpowers_le.mpr (mem_mulPowPrimeSubgroup_iff.mpr ⟨γ₀, rfl⟩)
    have hsup_le : Kp ⊔ mulTorsionSubgroup S p ≤ mulPowPrimeSubgroup S p :=
      sup_le hKp_le htor_le
    have hinf_le_p : Nat.card (Kp ⊓ mulTorsionSubgroup S p : Subgroup S) ≤ p := by
      have : Finite (Kp ⊓ mulTorsionSubgroup S p : Subgroup S) := Subtype.finite
      have hkill_p : ∀ z : (Kp ⊓ mulTorsionSubgroup S p : Subgroup S), z ^ p = 1 := fun z ↦
        Subtype.ext (mem_mulTorsionSubgroup_iff.mp z.2.2)
      have hexp_dvd_p : Monoid.exponent (Kp ⊓ mulTorsionSubgroup S p : Subgroup S) ∣ p :=
        Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hkill_p
      have hKp_cyc : IsCyclic Kp := Subgroup.isCyclic_zpowers _
      have hinf_cyc : IsCyclic (Kp ⊓ mulTorsionSubgroup S p : Subgroup S) :=
        isCyclic_of_le hKp_cyc inf_le_left
      obtain ⟨w, hw⟩ :=
        (Kp ⊓ mulTorsionSubgroup S p : Subgroup S).isCyclic_iff_exists_zpowers_eq.mp hinf_cyc
      have hw_mem : w ∈ (Kp ⊓ mulTorsionSubgroup S p : Subgroup S) := by
        rw [← hw]; exact Subgroup.mem_zpowers w
      rw [← hw, Nat.card_zpowers, ← orderOf_subgroup_elem hw_mem]
      exact Nat.le_of_dvd hp.pos
        (dvd_trans (Monoid.order_dvd_exponent (⟨w, hw_mem⟩ : ↥(Kp ⊓ mulTorsionSubgroup S p)))
          hexp_dvd_p)
    have hprod_id := card_sup_mul_card_inf_comm Kp (mulTorsionSubgroup S p)
    have hsup_le_card : Nat.card (Kp ⊔ mulTorsionSubgroup S p : Subgroup S) ≤
        Nat.card (mulPowPrimeSubgroup S p) := by
      have : Finite (mulPowPrimeSubgroup S p) := Subtype.finite
      exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hsup_le)
    have hpow_ge : a * ℓ ≤ Nat.card (mulPowPrimeSubgroup S p) := by
      have hmul : a * (p * ℓ) ≤ Nat.card (mulPowPrimeSubgroup S p) * p := by
        calc a * (p * ℓ) = Nat.card Kp * Nat.card (mulTorsionSubgroup S p) := by
              rw [hKp_card, htor_eq_p_ell]
          _ = Nat.card (Kp ⊔ mulTorsionSubgroup S p : Subgroup S) *
                Nat.card (Kp ⊓ mulTorsionSubgroup S p : Subgroup S) := hprod_id.symm
          _ ≤ Nat.card (mulPowPrimeSubgroup S p) * p :=
              Nat.mul_le_mul hsup_le_card hinf_le_p
      have hmul' : (a * ℓ) * p ≤ Nat.card (mulPowPrimeSubgroup S p) * p := by linarith
      exact Nat.le_of_mul_le_mul_right hmul' hp.pos
    have hS_ge : p ^ α * ℓ ^ 2 ≤ Nat.card S := by
      calc p ^ α * ℓ ^ 2 = (p * ℓ) * (a * ℓ) := by rw [hpa_eq_ap]; ring
        _ ≤ Nat.card (mulTorsionSubgroup S p) * Nat.card (mulPowPrimeSubgroup S p) :=
            Nat.mul_le_mul (le_of_eq htor_eq_p_ell.symm) hpow_ge
        _ = Nat.card S := card_mulTorsion_mul_card_mulPowPrime S p
    have hS_dvd_n : Nat.card S ∣ n := by
      dsimp only [S, n]
      rw [charSylowSubgroup_def, ← card_charGroup, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card (CommGroup.primaryComponent (CharGroup G) p)
    have hM_dvd_n : d ∣ n := by
      dsimp only [n]
      rw [← hM_card, ← card_charGroup, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card M
    have hcop_Sd : Nat.Coprime (Nat.card S) d := by
      rw [← hM_card]
      exact coprime_natCard_of_le_sylow_primeCompl hp le_rfl hM_le
    have hSd_dvd_n : d * Nat.card S ∣ n := hcop_Sd.symm.mul_dvd_of_dvd_of_dvd hM_dvd_n hS_dvd_n
    have he_le_Sd : e * ℓ ^ 2 ≤ d * Nat.card S := by
      rw [← he_eq]
      calc (d * p ^ α) * ℓ ^ 2 = d * (p ^ α * ℓ ^ 2) := by ring
        _ ≤ d * Nat.card S := Nat.mul_le_mul_left d hS_ge
    have heN_le : e * ℓ ^ 2 ≤ e * N := by
      calc e * ℓ ^ 2 ≤ d * Nat.card S := he_le_Sd
        _ ≤ n := Nat.le_of_dvd (by omega) hSd_dvd_n
        _ = e * N := (Nat.mul_div_cancel' he_dvd_n).symm
    exact Nat.le_of_mul_le_mul_left heN_le he_pos
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he_pos
  have hmN : m ≤ N - 1 := by
    have hm_lt : m < N := by
      by_contra! hle
      have : n ≤ k := by
        calc n = e * N := (Nat.mul_div_cancel' he_dvd_n).symm
          _ ≤ e * m := Nat.mul_le_mul_left e hle
          _ = k := Nat.mul_div_cancel' he_dvd
      omega
    omega
  have hp2 : 2 ≤ p := hp.two_le
  let η₀ : S := γ₀ ^ (p ^ (α - 1))
  have hη₀_ord : orderOf η₀ = p := by
    dsimp only [η₀]
    have hdiv_dvd : p ^ (α - 1) ∣ p ^ α := pow_dvd_pow p (by omega)
    rw [orderOf_pow' γ₀ (pow_ne_zero _ hp.ne_zero), hγ₀, Nat.gcd_eq_right hdiv_dvd,
      Nat.pow_div (by omega : α - 1 ≤ α) hp.pos, show α - (α - 1) = 1 by omega, pow_one]
  let L : Subgroup (CharGroup G) := Subgroup.zpowers η₀.1
  have hL_card : Nat.card L = p := by
    rw [Nat.card_zpowers, ← orderOf_subgroup_elem η₀.2, hη₀_ord]
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hL_card
    exact hp.ne_one hL_card.symm
  have hL_le : L ≤ S := Subgroup.zpowers_le.mpr η₀.2
  have hL_pow : L.subgroupOf S ≤ mulPowPrimeSubgroup S p := by
    intro y hy
    exact htor_le (mem_mulTorsionSubgroup_iff.mpr (by
      have hyL : y.1 ∈ L := hy
      have hord_dvd : orderOf (⟨y.1, hyL⟩ : L) ∣ p := by
        rw [← hL_card]
        exact orderOf_dvd_natCard (x := (⟨y.1, hyL⟩ : L))
      have hpow : (⟨y.1, hyL⟩ : L) ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
      have hval := congrArg Subtype.val hpow
      exact Subtype.ext hval))
  have hwt := local_weight_identity hp hloc hL_ne (Subgroup.isCyclic_zpowers η₀.1) hL_le
  rw [hL_card, hR_line L hL_le hL_card,
    ite_eq_left_iff.mpr (fun h ↦ absurd hL_pow h)] at hwt
  have hnorm_low : ‖designCoeffA n k (d * p)‖ * ((p : ℝ) - 1) = ((ℓ : ℝ) - 1) * ‖κ_p‖ := by
    have hnorm := congrArg norm hwt
    rw [norm_mul, norm_mul] at hnorm
    have hp_norm : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ p), Complex.norm_natCast,
        Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hℓ_norm : ‖(1 : ℂ) - (ℓ : ℂ)‖ = (ℓ : ℝ) - 1 := by
      rw [norm_sub_rev, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ ℓ), Complex.norm_natCast,
        Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    rw [hp_norm, hℓ_norm] at hnorm
    exact hnorm
  let C_top : Subgroup (CharGroup G) := Subgroup.zpowers γ₀.1
  have hC_top_card : Nat.card C_top = p ^ α := by
    rw [Nat.card_zpowers, ← orderOf_subgroup_elem γ₀.2, hγ₀]
  have hC_top_ne : C_top ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hC_top_card
    have := Nat.one_lt_pow (by omega : α ≠ 0) hp.one_lt
    omega
  have hC_top_le : C_top ≤ S := Subgroup.zpowers_le.mpr γ₀.2
  have hfilt_top : (cyclicSubgroupsContaining C_top).filter (fun E ↦ E ≤ S) = {C_top} := by
    ext E
    rw [Finset.mem_filter, mem_cyclicSubgroupsContaining_iff, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hE_cyc, hCE⟩, hE_le⟩ ↦ ?_,
      fun h ↦ by subst h; exact ⟨⟨Subgroup.isCyclic_zpowers _, le_rfl⟩, hC_top_le⟩⟩
    have hE_fin : Finite E := Subtype.finite
    refine (Subgroup.eq_of_le_of_card_ge hCE ?_).symm
    rw [hC_top_card]
    obtain ⟨γ, hγ⟩ := E.isCyclic_iff_exists_zpowers_eq.mp hE_cyc
    rw [← hγ, Nat.card_zpowers]
    have hγ_mem : γ ∈ S := hE_le (by rw [← hγ]; exact Subgroup.mem_zpowers γ)
    have hdvd : orderOf (⟨γ, hγ_mem⟩ : S) ∣ p ^ α := by
      rw [← hS_exp]
      exact Monoid.order_dvd_exponent (⟨γ, hγ_mem⟩ : S)
    rw [orderOf_subgroup_elem hγ_mem] at hdvd
    exact Nat.le_of_dvd (pow_pos hp.pos α) hdvd
  have htop_eq := hloc C_top hC_top_ne (Subgroup.isCyclic_zpowers _) hC_top_le
  rw [hfilt_top, Finset.sum_singleton, hC_top_card, he_eq] at htop_eq
  have hnorm_up : ‖κ_p‖ ≤ ‖designCoeffA n k e‖ * ((a : ℝ) * ((p : ℝ) - 1)) := by
    have hnorm := congrArg norm htop_eq
    rw [← hnorm, norm_mul]
    have hR_bound := norm_ramanujanSum_le_prime_pow hp (by omega : 1 ≤ α) hC_top_card
      (primaryPart G p x)
    have hbound_eq : ((p ^ (α - 1) * (p - 1) : ℕ) : ℝ) = (a : ℝ) * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hbound_eq] at hR_bound
    exact mul_le_mul_of_nonneg_left hR_bound (norm_nonneg _)
  have hdp_dvd_k : d * p ∣ k := by
    have hdp_e : d * p ∣ e := by rw [← he_eq, hpa_eq_ap]; ring_nf; exact dvd_mul_right (d * p) a
    exact dvd_trans hdp_e he_dvd
  have hA_dp_norm :
      ‖designCoeffA n k (d * p)‖ = (n : ℝ) * (((a * N - 2).choose (a * m - 1) : ℕ) : ℝ) := by
    rw [designCoeffA_of_dvd hdp_dvd_k, norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
      norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
    have hn_div : n / (d * p) = a * N := by
      have hn_eq : n = (d * p) * (a * N) := by
        calc n = e * N := (Nat.mul_div_cancel' he_dvd_n).symm
          _ = (d * p ^ α) * N := by rw [he_eq]
          _ = (d * p) * (a * N) := by rw [hpa_eq_ap]; ring
      rw [hn_eq, Nat.mul_div_cancel_left _ (Nat.mul_pos hd_pos hp.pos)]
    have hk_div : k / (d * p) = a * m := by
      have hk_eq : k = (d * p) * (a * m) := by
        calc k = e * m := (Nat.mul_div_cancel' he_dvd).symm
          _ = (d * p ^ α) * m := by rw [he_eq]
          _ = (d * p) * (a * m) := by rw [hpa_eq_ap]; ring
      rw [hk_eq, Nat.mul_div_cancel_left _ (Nat.mul_pos hd_pos hp.pos)]
    rw [hn_div, hk_div]
  have hA_e_norm : ‖designCoeffA n k e‖ = (n : ℝ) * (((N - 2).choose (m - 1) : ℕ) : ℝ) := by
    rw [designCoeffA_of_dvd he_dvd, norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
      norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
  have hbinom_real :
      ((a : ℝ) * ((ℓ : ℝ) - 1)) * (((N - 2).choose (m - 1) : ℕ) : ℝ) <
        (((a * N - 2).choose (a * m - 1) : ℕ) : ℝ) := by
    have hnat : ((a * (ℓ - 1) * (N - 2).choose (m - 1) : ℕ) : ℝ) <
        (((a * N - 2).choose (a * m - 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (binomial_estimate ha2 hℓ2 hN_card hm1 hmN)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hnat
    exact hnat
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp.two_le
    linarith
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr hℓ2
    linarith
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrict_A : ‖designCoeffA n k (d * p)‖ > (a : ℝ) * ((ℓ : ℝ) - 1) * ‖designCoeffA n k e‖ := by
    rw [hA_dp_norm, hA_e_norm]
    calc (a : ℝ) * ((ℓ : ℝ) - 1) * ((n : ℝ) * (((N - 2).choose (m - 1) : ℕ) : ℝ))
        = (n : ℝ) * (((a : ℝ) * ((ℓ : ℝ) - 1)) * (((N - 2).choose (m - 1) : ℕ) : ℝ)) := by ring
      _ < (n : ℝ) * (((a * N - 2).choose (a * m - 1) : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_left hbinom_real hn_pos_real
  have hcontra : ((ℓ : ℝ) - 1) * ‖κ_p‖ > ((ℓ : ℝ) - 1) * ‖κ_p‖ := by
    calc ((ℓ : ℝ) - 1) * ‖κ_p‖
        = ‖designCoeffA n k (d * p)‖ * ((p : ℝ) - 1) := hnorm_low.symm
      _ > ((a : ℝ) * ((ℓ : ℝ) - 1) * ‖designCoeffA n k e‖) * ((p : ℝ) - 1) :=
          mul_lt_mul_of_pos_right hstrict_A hp1_pos
      _ = ((ℓ : ℝ) - 1) * (‖designCoeffA n k e‖ * ((a : ℝ) * ((p : ℝ) - 1))) := by ring
      _ ≥ ((ℓ : ℝ) - 1) * ‖κ_p‖ := mul_le_mul_of_nonneg_left hnorm_up hℓ1_pos.le
  exact lt_irrefl _ hcontra

end PrimeLocalObstruction

end Papers.arxiv_2607_24426
