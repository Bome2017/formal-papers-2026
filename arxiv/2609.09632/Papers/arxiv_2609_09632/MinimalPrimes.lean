module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu,
"Stabilization index of V-number of powers of edge ideals of graphs",
arXiv:2609.09632 (v1), https://arxiv.org/abs/2609.09632v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_09632.Persistence
public import Papers.arxiv_2609_09632.EvenConnection

import Mathlib.Tactic.Linarith

/-!
# Minimal Associated Primes, Stabilization Detection, and the `κ(G)` Characterization

This module formalizes the Section 1–2 minimal-prime results of Hien–Vu (`arXiv:2609.09632`),
proven unconditionally under standard Lean axioms:

1. **Isolated-vertex / trivial-ideal stabilization (`vStabIndex_bot`)**:
   For `⊥ : Ideal (MvPolynomial V k)`, `vNumber ((⊥ : Ideal _) ^ t) = 0` for all `t ≥ 1`, hence
   `vStabIndex (⊥ : Ideal _) = 1`.
2. **Connected stabilization-index detection (`lem_index_0`) and `vstab(I(G)) ≤ κ(G)`
   (`lem_kappa_2`)**:
   Uses `vNumber_edgeIdeal_pow_eq_of_le` (`Persistence`) and `vNumber_le_two_mul_kappa_sub_one`
   (`EvenConnection`).
3. **Associated primes of `I(G)`, `[CHJV, Lemma 2.1]` (`deg_cover_eq_sub_one_of_colon_eq`),
   `lem_kappa_1`, and the minimal-prime threshold (`lem_kappa_min_prime`)**:
   Proves `Ass(I(G)) = Min(I(G))`, proves `deg_C(x^a) = t - 1` whenever `I(G)^t : x^a = P_C`
   for a minimal vertex cover `C`, deduces `t ≥ κ(G)` via Gallai–Edmonds Claims 1 & 2, and
   establishes `min {t ≥ 1 | ∃ P ∈ Min(I(G)), v_P(I(G)^t) = 2t - 1} = κ(G)`.

## Main declarations

- `Papers.arxiv_2609_09632.vNumber_bot_pow`,
  `Papers.arxiv_2609_09632.vStabIndex_bot`
- `Papers.arxiv_2609_09632.lem_index_0`,
  `Papers.arxiv_2609_09632.lem_kappa_2`
- `Papers.arxiv_2609_09632.mem_edgeIdeal_associatedPrimes_iff_minimalPrimes`,
  `Papers.arxiv_2609_09632.mem_edgeIdeal_pow_minimalPrimes_of_mem`,
  `Papers.arxiv_2609_09632.deg_cover_eq_sub_one_of_colon_eq`,
  `Papers.arxiv_2609_09632.lem_kappa_1`,
  `Papers.arxiv_2609_09632.lem_kappa_min_prime`

## Source correspondence

- `stablizationVNumber.tex` (Section 1, lines 294–306;
  Section 2, Lemma `lem_index_0` lines 402–415, Lemma `lem_kappa_1` lines 447–463,
  Lemma `lem_kappa_2` lines 465–485).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09632

open MvPolynomial SimpleGraph

/-! ### 1. Zero Ideal Stabilization and `lem_index_0` / `lem_kappa_2` -/

section ConnectedStabIndex

/-- For the zero ideal `⊥ : Ideal (MvPolynomial V k)` and `t ≥ 1`, `vNumber (⊥ ^ t) = 0`. -/
theorem vNumber_bot_pow {V k : Type*} [Field k] {t : ℕ} (ht : 1 ≤ t) :
    vNumber ((⊥ : Ideal (MvPolynomial V k)) ^ t) = 0 := by
  have hpow : (⊥ : Ideal (MvPolynomial V k)) ^ t = ⊥ := zero_pow (by omega)
  rw [hpow]
  exact MvPolynomial.vNumber_bot

/-- The `v`-stabilization index of the zero ideal `⊥` in `MvPolynomial V k` is `1`. -/
theorem vStabIndex_bot (V k : Type*) [Field k] :
    vStabIndex (⊥ : Ideal (MvPolynomial V k)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine vStabIndex_le_of_linear (a := 0) (b := 0) le_rfl fun t ht ↦ ?_
    simp [vNumber_bot_pow ht]
  · exact (vStabIndex_spec ⟨1, le_rfl, 0, 0, fun t ht ↦ by simp [vNumber_bot_pow ht]⟩).1

/-- For a finite connected nontrivial graph `G`, `vStabIndex (G.edgeIdeal k)` equals the
smallest `t ≥ 1` where `vNumber ((G.edgeIdeal k) ^ t) = 2 * t - 1`. -/
theorem lem_index_0 {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] :
    vStabIndex (G.edgeIdeal k) =
      sInf {t : ℕ | 1 ≤ t ∧ vNumber ((G.edgeIdeal k) ^ t) = 2 * t - 1} := by
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ vNumber ((G.edgeIdeal k) ^ t) = 2 * t - 1}
  have hk_mem : kappaInvariant G ∈ S :=
    ⟨(kappaInvariant_spec hconn).1, vNumber_le_two_mul_kappa_sub_one hconn⟩
  set t₀ := sInf S
  have ht₀_mem : t₀ ∈ S := Nat.sInf_mem (s := S) ⟨kappaInvariant G, hk_mem⟩
  obtain ⟨ht₀_ge, ht₀_eq⟩ := ht₀_mem
  have hlin : ∀ t : ℕ, t₀ ≤ t → (vNumber ((G.edgeIdeal k) ^ t) : ℤ) = 2 * t + (-1) := by
    intro t ht
    have hvt := vNumber_edgeIdeal_pow_eq_of_le (k := k) hconn ht₀_ge ht ht₀_eq
    have ht1 : 1 ≤ t := ht₀_ge.trans ht
    rw [hvt]
    omega
  have hle : vStabIndex (G.edgeIdeal k) ≤ t₀ := vStabIndex_le_of_linear ht₀_ge hlin
  set t₁ := vStabIndex (G.edgeIdeal k)
  obtain ⟨ht₁_ge, a, b, hstab⟩ := vStabIndex_spec ⟨t₀, ht₀_ge, 2, -1, hlin⟩
  let tstar := max t₀ t₁
  have h1 := hlin tstar (le_max_left _ _)
  have h2 := hlin (tstar + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))
  have hs1 := hstab tstar (le_max_right _ _)
  have hs2 := hstab (tstar + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
  have ha : a = 2 := by
    have htcast : ((tstar + 1 : ℕ) : ℤ) = (tstar : ℤ) + 1 := by push_cast; rfl
    rw [htcast] at h2 hs2
    have hdiff : a - 2 = 0 := by
      calc a - 2 = (a * ((tstar : ℤ) + 1) + b) - (a * (tstar : ℤ) + b) -
          ((2 * ((tstar : ℤ) + 1) + -1) - (2 * (tstar : ℤ) + -1)) := by ring
        _ = 0 := by rw [← hs2, ← hs1, ← h2, ← h1]; ring
    linarith
  have hb : b = -1 := by
    rw [ha] at hs1
    linarith [h1, hs1]
  have hvt₁ : (vNumber ((G.edgeIdeal k) ^ t₁) : ℤ) = 2 * (t₁ : ℤ) - 1 := by
    have h := hstab t₁ le_rfl
    rw [ha, hb] at h
    omega
  have ht₁_mem : t₁ ∈ S := ⟨ht₁_ge, by omega⟩
  exact le_antisymm hle (Nat.sInf_le ht₁_mem)

/-- **Upper bound via `κ(G)`** (`lem_kappa_2`): for every finite connected graph `G`,
`vStabIndex (G.edgeIdeal k) ≤ kappaInvariant G`. -/
theorem lem_kappa_2 {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) :
    vStabIndex (G.edgeIdeal k) ≤ kappaInvariant G := by
  by_cases hnt : Nontrivial V
  · rw [lem_index_0 hconn]
    exact Nat.sInf_le ⟨(kappaInvariant_spec hconn).1, vNumber_le_two_mul_kappa_sub_one hconn⟩
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro hadj
      exact G.ne_of_adj hadj (Subsingleton.elim u v)
    have hIbot : G.edgeIdeal k = ⊥ := by
      rw [hbot, SimpleGraph.edgeIdeal_def]
      simp [bot_adj]
    rw [hIbot, vStabIndex_bot]
    exact (kappaInvariant_spec hconn).1

end ConnectedStabIndex

/-! ### 2. Minimal Primes of `I(G)`, `[CHJV, Lemma 2.1]`, and `lem_kappa_1` -/

section MinimalPrimesAndKappa

private lemma mem_edgeIdeal_iff_exists_adj {V R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {a : V →₀ ℕ} :
    monomial a (1 : R) ∈ G.edgeIdeal R ↔
      ∃ u v : V, G.Adj u v ∧ Finsupp.single u 1 + Finsupp.single v 1 ≤ a := by
  rw [← pow_one (G.edgeIdeal R), monomial_one_mem_edgeIdeal_pow_iff_exists_edges]
  constructor
  · rintro ⟨u, v, hadj, hle⟩
    refine ⟨u ⟨0, Nat.zero_lt_one⟩, v ⟨0, Nat.zero_lt_one⟩, hadj ⟨0, Nat.zero_lt_one⟩, ?_⟩
    simpa using hle
  · rintro ⟨u, v, hadj, hle⟩
    refine ⟨fun _ ↦ u, fun _ ↦ v, fun _ ↦ hadj, ?_⟩
    simpa using hle

/-- Over a field `k` and finite `V`, the associated primes of `G.edgeIdeal k` coincide with its
minimal primes. -/
theorem mem_edgeIdeal_associatedPrimes_iff_minimalPrimes {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {P : Ideal (MvPolynomial V k)} :
    P ∈ (G.edgeIdeal k).associatedPrimes ↔ P ∈ (G.edgeIdeal k).minimalPrimes := by
  constructor
  · intro hP
    obtain ⟨C, rfl⟩ := exists_coordVarIdeal_of_mem_associatedPrimes (isMonomialIdeal_edgeIdeal G) hP
    obtain ⟨a, hcol, -⟩ := exists_monomial_witness_localVNumber (isMonomialIdeal_edgeIdeal G) hP
    have ha_not : monomial a (1 : k) ∉ G.edgeIdeal k := fun hmem ↦ by
      have h1 : (1 : MvPolynomial V k) ∈ coordVarIdeal k C := by
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, one_mul]
        exact hmem
      exact (isPrime_coordVarIdeal k C).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    let S : Set V := (a.support : Set V)
    have hSind : G.IsIndepSet S := by
      rw [isIndepSet_iff]
      intro u hu v hv huv hadj
      apply ha_not
      refine mem_edgeIdeal_iff_exists_adj.mpr ⟨u, v, hadj, fun w ↦ ?_⟩
      have hau : 1 ≤ a u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
      have hav : 1 ≤ a v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      rw [Finsupp.add_apply]
      by_cases hwu : w = u
      · subst hwu; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]; exact hau
      · by_cases hwv : w = v
        · subst hwv; rw [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_same]; exact hav
        · rw [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_of_ne hwv]; exact Nat.zero_le _
    have hCeq : C = openNbhd G S := by
      ext c
      rw [← X_mem_coordVarIdeal_iff (R := k), ← hcol, Submodule.mem_colon_singleton, smul_eq_mul,
        X, monomial_mul_monomial, one_mul, mem_edgeIdeal_iff_exists_adj, mem_openNbhd_iff]
      constructor
      · rintro ⟨u, v, hadj, hle⟩
        have huc_or_vc : u = c ∨ v = c := by
          by_contra! hne
          apply ha_not
          refine mem_edgeIdeal_iff_exists_adj.mpr ⟨u, v, hadj, fun w ↦ ?_⟩
          have hw := hle w
          rw [Finsupp.add_apply] at hw ⊢
          rw [Finsupp.add_apply] at hw
          by_cases hwc : w = c
          · subst hwc
            rw [Finsupp.single_eq_of_ne hne.1.symm, Finsupp.single_eq_of_ne hne.2.symm, zero_add]
            exact Nat.zero_le _
          · rw [Finsupp.single_eq_of_ne hwc, zero_add] at hw
            exact hw
        rcases huc_or_vc with rfl | rfl
        · have hvle := hle v
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hadj.ne.symm,
            Finsupp.single_eq_same] at hvle
          exact ⟨v, Finsupp.mem_support_iff.mpr (by omega), hadj.symm⟩
        · have hule := hle u
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hadj.ne] at hule
          exact ⟨u, Finsupp.mem_support_iff.mpr (by omega), hadj⟩
      · rintro ⟨u, huS, huc⟩
        refine ⟨u, c, huc, fun w ↦ ?_⟩
        have hau : 1 ≤ a u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp huS)
        rw [Finsupp.add_apply, Finsupp.add_apply]
        by_cases hwu : w = u
        · subst hwu
          rw [Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hwu, zero_add]
          exact Nat.le_add_right _ _
    have hCcov : G.IsVertexCover C := by
      apply isVertexCover_of_coordVarIdeal_mem_associatedPrimes_pow (t := 1) (R := k)
      rwa [pow_one]
    have hCmin : G.IsMinimalVertexCover C :=
      hCeq ▸ isMinimalVertexCover_openNbhd_of_isIndepSet hSind (hCeq ▸ hCcov)
    exact mem_edgeIdeal_minimalPrimes_iff.mpr ⟨C, hCmin, rfl⟩
  · exact fun h ↦ minimalPrimes_subset_associatedPrimes_ideal (G.edgeIdeal k) h

/-- Every minimal prime of `G.edgeIdeal R` is a minimal prime of `(G.edgeIdeal R) ^ t` for
`t ≥ 1`. -/
theorem mem_edgeIdeal_pow_minimalPrimes_of_mem {V R : Type*} [CommSemiring R]
    {G : SimpleGraph V} {P : Ideal (MvPolynomial V R)} {t : ℕ} (ht : 1 ≤ t)
    (hP : P ∈ (G.edgeIdeal R).minimalPrimes) :
    P ∈ ((G.edgeIdeal R) ^ t).minimalPrimes := by
  refine ⟨⟨hP.1.1, (Ideal.pow_le_self (by omega : t ≠ 0)).trans hP.1.2⟩,
    fun Q ⟨hQprime, hQpow⟩ hQP ↦ hP.2 ⟨hQprime, fun x hx ↦ ?_⟩ hQP⟩
  exact hQprime.mem_of_pow_mem t (hQpow (Ideal.pow_mem_pow hx t))

private lemma prod_monomial_one_eq {V R ι : Type*} [CommSemiring R] (s : Finset ι)
    (e : ι → V →₀ ℕ) :
    (∏ i ∈ s, monomial (e i) (1 : R)) = monomial (∑ i ∈ s, e i) (1 : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial, one_mul]

private lemma prod_pow_mem_ideal_pow_sum {A ι : Type*} [CommSemiring A] (s : Finset ι)
    (I : Ideal A) (f : ι → A) (e : ι → ℕ) (hf : ∀ i ∈ s, f i ∈ I) :
    (∏ i ∈ s, (f i) ^ (e i)) ∈ I ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hf i (Finset.mem_insert_self i s)) _)
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **`[CHJV, Lemma 2.1]`**: if `C` is a nonempty minimal vertex cover of `G` and
`((G.edgeIdeal k) ^ t).colon {monomial a 1} = coordVarIdeal k C` (`t ≥ 1`), then the total
`C`-degree of `a` equals `t - 1`. -/
theorem deg_cover_eq_sub_one_of_colon_eq {V k : Type*} [Finite V] [Field k]
    {G : SimpleGraph V} {C : Set V} (hCmin : G.IsMinimalVertexCover C) (hCne : C.Nonempty)
    {t : ℕ} (ht : 1 ≤ t) {a : V →₀ ℕ}
    (hcol : ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} = coordVarIdeal k C) :
    (∑ c ∈ (Set.toFinite C).toFinset, a c) = t - 1 := by
  classical
  let C_fin : Finset V := (Set.toFinite C).toFinset
  have hmemC : ∀ {v : V}, v ∈ C_fin ↔ v ∈ C := fun {v} ↦ Set.Finite.mem_toFinset _
  have hge : t - 1 ≤ ∑ c ∈ C_fin, a c := by
    obtain ⟨c₀, hc₀⟩ := hCne
    have hXc : (X c₀ : MvPolynomial V k) ∈ ((G.edgeIdeal k) ^ t).colon {monomial a (1 : k)} := by
      rw [hcol]
      exact X_mem_coordVarIdeal_iff.mpr hc₀
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul,
      monomial_one_mem_edgeIdeal_pow_iff_exists_edges] at hXc
    obtain ⟨u, v, hadj, hle⟩ := hXc
    have hsum_ge : t ≤ ∑ i : Fin t,
        ∑ c ∈ C_fin, ((Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) (1 : ℕ)) c) := by
      calc t = ∑ _i : Fin t, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin t,
            ∑ c ∈ C_fin, ((Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) (1 : ℕ)) c) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases hCmin.isVertexCover (hadj i) with huC | hvC
          · have h1 : 1 ≤ (Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) (1 : ℕ)) (u i) := by
              rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
            exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hmemC.mpr huC))
          · have h1 : 1 ≤ (Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) (1 : ℕ)) (v i) := by
              rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
            exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hmemC.mpr hvC))
    have hle_sum : (∑ i : Fin t,
        ∑ c ∈ C_fin, ((Finsupp.single (u i) (1 : ℕ) + Finsupp.single (v i) (1 : ℕ)) c)) ≤
        ∑ c ∈ C_fin, ((Finsupp.single c₀ (1 : ℕ) + a) c) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have hc := hle c
      rwa [Finset.sum_apply'] at hc
    have hc0_sum : ∑ c ∈ C_fin, ((Finsupp.single c₀ (1 : ℕ) + a) c) =
        1 + ∑ c ∈ C_fin, a c := by
      simp_rw [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
      simp only [Finset.sum_ite_eq, hmemC.mpr hc₀, ↓reduceIte]
    omega
  have hle : ∑ c ∈ C_fin, a c ≤ t - 1 := by
    by_contra! hgt
    have htm : t ≤ ∑ c ∈ C_fin, a c := by omega
    have hnb : ∀ c ∈ C, ∃ w ∉ C, G.Adj c w := by
      intro c hc
      have hnot_cov : ¬ G.IsVertexCover (C \ {c}) := fun hsub ↦
        (isMinimalVertexCover_iff.mp hCmin).2 hsub Set.sdiff_subset hc |>.2 rfl
      rw [SimpleGraph.IsVertexCover] at hnot_cov
      push Not at hnot_cov
      obtain ⟨x, y, hadj, hx, hy⟩ := hnot_cov
      rcases hCmin.isVertexCover hadj with hxC | hyC
      · have hxc : x = c := by_contra fun hne ↦ hx ⟨hxC, hne⟩
        have hyC' : y ∉ C := fun hyC ↦ hy ⟨hyC, fun heq ↦ hadj.ne (hxc.trans heq.symm)⟩
        exact ⟨y, hyC', hxc ▸ hadj⟩
      · have hyc : y = c := by_contra fun hne ↦ hy ⟨hyC, hne⟩
        have hxC' : x ∉ C := fun hxC ↦ hx ⟨hxC, fun heq ↦ hadj.ne (heq.trans hyc.symm)⟩
        exact ⟨x, hxC', (hyc ▸ hadj).symm⟩
    choose u hu_not hu_adj using hnb
    let g : MvPolynomial V k :=
      ∏ c ∈ C_fin.attach, (X (u c.1 (hmemC.mp c.2)) : MvPolynomial V k) ^ a c.1
    let a_C : V →₀ ℕ := ∑ c ∈ C_fin, a c • Finsupp.single c 1
    let a_Cc : V →₀ ℕ := a - a_C
    have ha_split : a = a_C + a_Cc := by
      ext v
      simp only [a_Cc, Finsupp.add_apply, Finsupp.tsub_apply, a_C, Finset.sum_apply',
        Finsupp.smul_apply, smul_eq_mul]
      by_cases hv : v ∈ C_fin
      · have hsingle : (∑ x ∈ C_fin, a x * (Finsupp.single x (1 : ℕ)) v) = a v := by
          rw [Finset.sum_eq_single v
            (fun w _ hne ↦ by rw [Finsupp.single_eq_of_ne hne.symm, mul_zero])
            (fun h ↦ (h hv).elim)]
          rw [Finsupp.single_eq_same, mul_one]
        rw [hsingle]
        exact (Nat.add_sub_of_le (le_refl _)).symm
      · have hzero : (∑ x ∈ C_fin, a x * (Finsupp.single x (1 : ℕ)) v) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            have hne : w ≠ v := fun heq ↦ hv (heq ▸ hw)
            rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
        rw [hzero, Nat.sub_zero, zero_add]
    have ha_C_mon : monomial a_C (1 : k) =
        ∏ c ∈ C_fin.attach, (X c.1 : MvPolynomial V k) ^ a c.1 := by
      have hprod : ∏ c ∈ C_fin.attach, (X c.1 : MvPolynomial V k) ^ a c.1 =
          ∏ c ∈ C_fin, monomial (a c • Finsupp.single c 1) (1 : k) := by
        rw [Finset.prod_attach C_fin (fun c ↦ (X c : MvPolynomial V k) ^ a c)]
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        rw [X, monomial_pow, one_pow]
      rw [hprod, prod_monomial_one_eq]
    have hga_mem : g * monomial a (1 : k) ∈ (G.edgeIdeal k) ^ t := by
      have hfactor : g * monomial a (1 : k) =
          (∏ c ∈ C_fin.attach,
            ((X (u c.1 (hmemC.mp c.2)) * X c.1 : MvPolynomial V k)) ^ a c.1) *
            monomial a_Cc (1 : k) := by
        conv_lhs => rw [ha_split, ← one_mul (1 : k), ← monomial_mul_monomial, ha_C_mon]
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        rw [mul_pow]
      rw [hfactor]
      refine Ideal.mul_mem_right _ _ ?_
      have hpow_m : (∏ c ∈ C_fin.attach,
          ((X (u c.1 (hmemC.mp c.2)) * X c.1 : MvPolynomial V k)) ^ a c.1) ∈
          (G.edgeIdeal k) ^ (∑ c ∈ C_fin, a c) := by
        have hsum : (∑ c ∈ C_fin.attach, a c.1) = ∑ c ∈ C_fin, a c :=
          Finset.sum_attach C_fin a
        rw [← hsum]
        exact prod_pow_mem_ideal_pow_sum C_fin.attach (G.edgeIdeal k)
          (fun c ↦ X (u c.1 (hmemC.mp c.2)) * X c.1) (fun c ↦ a c.1)
          (fun c _ ↦ mul_X_mem_edgeIdeal_of_adj k (hu_adj c.1 (hmemC.mp c.2)).symm)
      exact Ideal.pow_le_pow_right htm hpow_m
    have hg_P : g ∈ coordVarIdeal k C := by
      rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
      exact hga_mem
    obtain ⟨c, _, hcP⟩ := (isPrime_coordVarIdeal k C).prod_mem_iff.mp hg_P
    have hX := (isPrime_coordVarIdeal k C).mem_of_pow_mem _ hcP
    exact hu_not c.1 (hmemC.mp c.2) (X_mem_coordVarIdeal_iff.mp hX)
  change (∑ c ∈ C_fin, a c) = t - 1
  omega

private lemma exists_matched_inA_of_card_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a : V →₀ ℕ} (h1 : ∀ M ∈ (parallelization G a).gallaiEdmondsComps Finset.univ, M.card = 1)
    {M : Finset (Σ v : V, Fin (a v))}
    (hM : M ∈ (parallelization G a).gallaiEdmondsComps Finset.univ)
    {m : (Σ v : V, Fin (a v)) → Option (Σ v : V, Fin (a v))}
    (hm : (parallelization G a).IsMatchOn Finset.univ m)
    (hmatched : ∀ x ∈ M, m x ≠ none) :
    ∃ x ∈ M, ∃ y ∈ (parallelization G a).gallaiEdmondsA Finset.univ, m x = some y := by
  classical
  let K := parallelization G a
  have hprops := K.gallaiEdmondsComps_props Finset.univ
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (h1 M hM)
  have hxM : x ∈ M := hx ▸ Finset.mem_singleton_self x
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr (hmatched x hxM))
  have hadj : K.Adj x y := (hm.1 x y hy).2.2
  have hy_notD : y ∉ K.gallaiEdmondsD Finset.univ := fun hyD ↦ by
    have hne : x ≠ y := K.ne_of_adj hadj
    have hyM : y ∈ M := hprops.2.1 M hM x hxM y hyD hadj
    exact hne ((Finset.mem_singleton.mp (hx ▸ hxM)).trans
      (Finset.mem_singleton.mp (hx ▸ hyM)).symm)
  exact ⟨x, hxM, y, mem_gallaiEdmondsA.mpr
    ⟨Finset.mem_univ _, hy_notD, x, (hprops.1 M hM).2.1 hxM, hadj⟩, hy⟩

/-- **Lower bound via `κ(G)`** (`lem_kappa_1`): if `G` is a finite connected graph,
`P ∈ (G.edgeIdeal k).associatedPrimes`, and `((G.edgeIdeal k) ^ t).colon {f} = P` with
`f.totalDegree = 2 * t - 1`, then `kappaInvariant G ≤ t`. -/
theorem lem_kappa_1 {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) {P : Ideal (MvPolynomial V k)}
    (hP : P ∈ (G.edgeIdeal k).associatedPrimes) {t : ℕ} {f : MvPolynomial V k}
    (hdeg : f.totalDegree = 2 * t - 1) (hcol : ((G.edgeIdeal k) ^ t).colon {f} = P) :
    kappaInvariant G ≤ t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hPprime : P.IsPrime := (mem_associatedPrimes_iff_isPrime_exists_colon_eq.mp hP).1
  have ht : 1 ≤ t := by
    by_contra ht0
    have heq0 : t = 0 := by omega
    rw [heq0, pow_zero, Ideal.one_eq_top] at hcol
    have htop : (⊤ : Ideal (MvPolynomial V k)).colon {f} = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ Submodule.mem_colon_singleton.mpr Submodule.mem_top
    exact hPprime.ne_top (hcol.symm.trans htop)
  by_cases hnt : Nontrivial V
  · obtain ⟨Cv, rfl⟩ :=
      exists_coordVarIdeal_of_mem_associatedPrimes (isMonomialIdeal_edgeIdeal G) hP
    have hPmin := mem_edgeIdeal_associatedPrimes_iff_minimalPrimes.mp hP
    obtain ⟨C', hCmin', hCC'⟩ := mem_edgeIdeal_minimalPrimes_iff.mp hPmin
    have hCmin : G.IsMinimalVertexCover Cv := (coordVarIdeal_inj hCC').symm ▸ hCmin'
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨w₀, hvw⟩ := exists_ne v₀
    have hGne : G ≠ ⊥ := by
      intro hbot
      obtain ⟨p⟩ := hconn v₀ w₀
      cases p with
      | nil => exact hvw rfl
      | cons hadj _ => exact (bot_adj _ _).mp (hbot ▸ hadj)
    have hCne : Cv.Nonempty := by
      obtain ⟨u, v, hadj⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hGne
      exact (hCmin.isVertexCover hadj).elim (fun hu ↦ ⟨u, hu⟩) (fun hv ↦ ⟨v, hv⟩)
    obtain ⟨a, -, ha_col, ha_deg_le⟩ :=
      exists_monomial_colon_eq_of_colon_eq ((isMonomialIdeal_edgeIdeal G).pow t) hcol
    have hPa : coordVarIdeal k Cv ∈ ((G.edgeIdeal k) ^ t).associatedPrimes :=
      mem_associatedPrimes_of_colon_eq hPprime ha_col
    have ha_deg_ge := two_mul_sub_one_le_localVNumber_edgeIdeal_pow hGne ht hPa
    have ha_le_local : localVNumber ((G.edgeIdeal k) ^ t) (coordVarIdeal k Cv) ≤
        (monomial a (1 : k)).totalDegree :=
      localVNumber_le_totalDegree_of_monomial ha_col
    have ha_deg : (a.sum fun _ e ↦ e) = 2 * t - 1 := by
      rw [← totalDegree_monomial (R := k) a (one_ne_zero : (1 : k) ≠ 0)]
      omega
    let K := parallelization G a
    let D := K.gallaiEdmondsD Finset.univ
    let A := K.gallaiEdmondsA Finset.univ
    let Comps := K.gallaiEdmondsComps Finset.univ
    have hclaim1 := claim1_mem_cover_iff_mem_openNbhd_D ht ha_deg hCne ha_col
    have hCempty := claim2_gallaiEdmondsC_eq_empty ht ha_deg hCmin.isVertexCover hCne ha_col
    have hComps_card := card_gallaiEdmondsComps_eq_card_A_add_one ht ha_deg hCne ha_col
    have hD_notC : ∀ d ∈ D, d.1 ∉ Cv := fun d hd hdC ↦ by
      have hnot_cov : ¬ G.IsVertexCover (Cv \ {d.1}) := fun hsub ↦
        (isMinimalVertexCover_iff.mp hCmin).2 hsub Set.sdiff_subset hdC |>.2 rfl
      rw [SimpleGraph.IsVertexCover] at hnot_cov
      push Not at hnot_cov
      obtain ⟨x, y, hadj, hx, hy⟩ := hnot_cov
      rcases hCmin.isVertexCover hadj with hxC | hyC
      · have hxd : x = d.1 := by_contra fun hne ↦ hx ⟨hxC, hne⟩
        have hyC' : y ∉ Cv := fun hyC ↦ hy ⟨hyC, fun heq ↦ hadj.ne (hxd.trans heq.symm)⟩
        exact hyC' ((hclaim1 y).mpr ⟨d, hd, hxd ▸ hadj⟩)
      · have hyd : y = d.1 := by_contra fun hne ↦ hy ⟨hyC, hne⟩
        have hxC' : x ∉ Cv := fun hxC ↦ hx ⟨hxC, fun heq ↦ hadj.ne (heq.trans hyd.symm)⟩
        exact hxC' ((hclaim1 x).mpr ⟨d, hd, (hyd ▸ hadj).symm⟩)
    let X : Set V := Sigma.fst '' (D : Set (Σ v : V, Fin (a v)))
    have hX_fin : X.Finite := Set.toFinite X
    have hX_ind : G.IsIndepSet X := by
      rw [isIndepSet_iff]
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩ _ hadj
      rcases hCmin.isVertexCover hadj with h1 | h2
      · exact hD_notC d₁ hd₁ h1
      · exact hD_notC d₂ hd₂ h2
    have hX_nbhd : openNbhd G X = Cv := by
      ext v
      simp only [mem_openNbhd_iff, X, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
      exact (hclaim1 v).symm
    have hX_cov : G.IsVertexCover (openNbhd G X) := hX_nbhd ▸ hCmin.isVertexCover
    have hprops := K.gallaiEdmondsComps_props Finset.univ
    have hM_card1 : ∀ M ∈ Comps, M.card = 1 := fun M hM ↦ by
      by_contra hne1
      obtain ⟨x, hxM⟩ := (hprops.1 M hM).1
      have hgt1 : 1 < M.card := by
        have := Finset.card_pos.mpr ⟨x, hxM⟩
        omega
      obtain ⟨y, hyM, hxy⟩ := Finset.exists_mem_ne hgt1 x
      obtain ⟨p⟩ := (hprops.1 M hM).2.2 ⟨x, hxM⟩ ⟨y, hyM⟩
      cases p with
      | nil => exact hxy rfl
      | @cons _ z _ hadj _ =>
        have hzD : z.1 ∈ D := (hprops.1 M hM).2.1 z.2
        have hxD : x ∈ D := (hprops.1 M hM).2.1 hxM
        have hadjG : G.Adj x.1 z.1.1 := parallelization_adj.mp hadj
        exact hX_ind ⟨x, hxD, rfl⟩ ⟨z.1, hzD, rfl⟩ hadjG.ne hadjG
    have hComps_ne : Comps.Nonempty := Finset.card_pos.mp (by
      change 0 < ((parallelization G a).gallaiEdmondsComps Finset.univ).card
      rw [hComps_card]
      exact Nat.succ_pos _)
    have hD_card : D.card = Comps.card := by
      change (K.gallaiEdmondsD Finset.univ).card = Comps.card
      rw [← hprops.2.2.2, Finset.card_biUnion hprops.2.2.1]
      calc ∑ M ∈ Comps, M.card = ∑ _M ∈ Comps, 1 := Finset.sum_congr rfl hM_card1
        _ = Comps.card := by simp
    have hDA_univ : D ∪ A = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_contra hnot
      rw [not_or] at hnot
      have hxC : x ∈ gallaiEdmondsC K Finset.univ :=
        mem_gallaiEdmondsC.mpr ⟨Finset.mem_univ _, hnot.1, hnot.2⟩
      rw [hCempty] at hxC
      exact Finset.notMem_empty x hxC
    have hDA_disj : Disjoint D A := K.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
    have hcard_K : Fintype.card (Σ v : V, Fin (a v)) = 2 * t - 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ha_deg
      rw [Fintype.card_sigma]
      simpa [Fintype.card_fin] using ha_deg
    have hD_eq_t : D.card = t := by
      have hsum : D.card + A.card = 2 * t - 1 := by
        rw [← Finset.card_union_of_disjoint hDA_disj, hDA_univ, Finset.card_univ, hcard_K]
      have hComps_eq : Comps.card = A.card + 1 := hComps_card
      omega
    have hX_conn : ((G.graphPower 2).induce X).Connected := by
      let H₂ := (G.graphPower 2).induce X
      obtain ⟨M₀, hM₀⟩ := hComps_ne
      obtain ⟨d₀, hd₀M₀⟩ := (hprops.1 M₀ hM₀).1
      have hd₀D : d₀ ∈ D := (hprops.1 M₀ hM₀).2.1 hd₀M₀
      have hx₀X : d₀.1 ∈ X := ⟨d₀, hd₀D, rfl⟩
      by_contra hnot_conn
      let W₁ : Set V := {v ∈ X | ∃ hv : v ∈ X, H₂.Reachable ⟨d₀.1, hx₀X⟩ ⟨v, hv⟩}
      let Comps₁ := Comps.filter fun M ↦ ∃ d ∈ M, d.1 ∈ W₁
      let Comps₂ := Comps \ Comps₁
      have hM₀_in : M₀ ∈ Comps₁ :=
        Finset.mem_filter.mpr ⟨hM₀, d₀, hd₀M₀, hx₀X, hx₀X, Reachable.refl _⟩
      have hComps₂_ne : Comps₂.Nonempty := by
        by_contra hnot₂
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot₂
        apply hnot_conn
        have : Nonempty X := ⟨⟨d₀.1, hx₀X⟩⟩
        refine ⟨fun ⟨u, huX⟩ ⟨v, hvX⟩ ↦ ?_⟩
        have hreach : ∀ z (hz : z ∈ X), H₂.Reachable ⟨d₀.1, hx₀X⟩ ⟨z, hz⟩ := fun z hz ↦ by
          obtain ⟨dz, hdzD, hdz_eq⟩ := id hz
          have hzD : dz ∈ K.gallaiEdmondsD Finset.univ := hdzD
          rw [← hprops.2.2.2, Finset.mem_biUnion] at hzD
          obtain ⟨Mz, hMz, hdzMz⟩ := hzD
          obtain ⟨d₁, hd₁Mz, hW₁⟩ := (Finset.mem_filter.mp (hnot₂ hMz)).2
          obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp (hM_card1 Mz hMz)
          have heq : dz = d₁ := (Finset.mem_singleton.mp (hx₁ ▸ hdzMz)).trans
            (Finset.mem_singleton.mp (hx₁ ▸ hd₁Mz)).symm
          obtain ⟨_, hzX, hreach⟩ := hW₁
          have hpt : (⟨d₁.1, hzX⟩ : X) = ⟨z, hz⟩ :=
            Subtype.ext ((congrArg Sigma.fst heq.symm).trans hdz_eq)
          exact hpt ▸ hreach
        exact (hreach u huX).symm.trans (hreach v hvX)
      let A₁ := A.filter fun y ↦ ∃ d ∈ Comps₁.biUnion id, K.Adj y d
      let A₂ := A.filter fun y ↦ ∃ d ∈ Comps₂.biUnion id, K.Adj y d
      have hA_disj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        obtain ⟨-, d₁, hd₁, hy₁_adj⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨-, d₂, hd₂, hy₂_adj⟩ := Finset.mem_filter.mp hy₂
        obtain ⟨M₁, hM₁, hd₁M₁⟩ := Finset.mem_biUnion.mp hd₁
        obtain ⟨M₂, hM₂, hd₂M₂⟩ := Finset.mem_biUnion.mp hd₂
        obtain ⟨d₁', hd₁'M₁, _, hx₁X, hreach₁⟩ := (Finset.mem_filter.mp hM₁).2
        obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp (hM_card1 M₁ (Finset.mem_filter.mp hM₁).1)
        have hd₁_eq : d₁ = d₁' := (Finset.mem_singleton.mp (hx₁ ▸ hd₁M₁)).trans
          (Finset.mem_singleton.mp (hx₁ ▸ hd₁'M₁)).symm
        have hd₁W₁ : d₁.1 ∈ W₁ := by rw [hd₁_eq]; exact ⟨hx₁X, hx₁X, hreach₁⟩
        have hd₂_notW₁ : d₂.1 ∉ W₁ := fun hd₂W₁ ↦
          (Finset.mem_sdiff.mp hM₂).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hM₂).1, d₂, hd₂M₂, hd₂W₁⟩)
        have hne_d : d₁.1 ≠ d₂.1 := fun heq ↦ hd₂_notW₁ (heq ▸ hd₁W₁)
        have hadj₁ : G.Adj d₁.1 y.1 := (parallelization_adj.mp hy₁_adj).symm
        have hadj₂ : G.Adj y.1 d₂.1 := parallelization_adj.mp hy₂_adj
        have hed2 : G.edist d₁.1 d₂.1 ≤ 2 :=
          (Walk.cons hadj₁ (Walk.cons hadj₂ .nil)).edist_le
        have hx₂ : d₂.1 ∈ X :=
          ⟨d₂, (hprops.1 M₂ (Finset.mem_sdiff.mp hM₂).1).2.1 hd₂M₂, rfl⟩
        have hgp : H₂.Adj ⟨d₁.1, hd₁W₁.1⟩ ⟨d₂.1, hx₂⟩ :=
          graphPower_adj.mpr ⟨hne_d, hed2⟩
        have hpt : (⟨d₁.1, hd₁W₁.1⟩ : X) = ⟨d₁'.1, hx₁X⟩ :=
          Subtype.ext (congrArg Sigma.fst hd₁_eq)
        have hreach₂ : H₂.Reachable ⟨d₀.1, hx₀X⟩ ⟨d₂.1, hx₂⟩ :=
          (hpt ▸ hreach₁).trans hgp.reachable
        exact hd₂_notW₁ ⟨hx₂, hx₂, hreach₂⟩
      have hall_bound : ∀ {Comps' : Finset (Finset (Σ v : V, Fin (a v)))}
          {A' : Finset (Σ v : V, Fin (a v))} {d_omit : Σ v : V, Fin (a v)},
          Comps' ⊆ Comps →
          (∀ M ∈ Comps', d_omit ∉ M) →
          d_omit ∈ D →
          (∀ y ∈ A, ∀ d ∈ Comps'.biUnion id, K.Adj y d → y ∈ A') →
          Comps'.card ≤ A'.card := by
        intro Comps' A' d_omit hsub hnot_omit hd_omit hAin
        obtain ⟨-, m, hm, hm_max, hmd⟩ := mem_gallaiEdmondsD.mp hd_omit
        have hm_none : ∀ z, m z = none ↔ z = d_omit := by
          have hunm : unmatchedOn Finset.univ m = 1 := by
            have hsum := matchedOn_add_unmatchedOn Finset.univ m
            rw [Finset.card_univ, hm_max, hcard_K,
              parallelization_maxMatchedOn_eq_of_colon_eq ht ha_deg hCne ha_col] at hsum
            omega
          rw [unmatchedOn_def] at hunm
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hunm
          have hdu : d_omit = u := Finset.mem_singleton.mp
            (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmd⟩)
          subst hdu
          intro z
          have hmem : z ∈ Finset.univ.filter (fun w ↦ m w = none) ↔
              z ∈ ({d_omit} : Finset _) := by
            rw [hu]
          simpa using hmem
        have hex_match : ∀ M ∈ Comps', ∃ y ∈ A', ∃ x ∈ M, m x = some y := fun M hM ↦ by
          obtain ⟨x, hxM, y, hyA, hxy⟩ := exists_matched_inA_of_card_one hM_card1 (hsub hM) hm
            (fun x hx heq ↦ hnot_omit M hM ((hm_none x).mp heq ▸ hx))
          exact ⟨y, hAin y hyA x (Finset.mem_biUnion.mpr ⟨M, hM, hxM⟩) (hm.1 x y hxy).2.2.symm,
            x, hxM, hxy⟩
        choose matchA hmatchA matchX hmatchX hmatchEq using hex_match
        refine Finset.card_le_card_of_injOn (fun M ↦ if h : M ∈ Comps' then matchA M h else d_omit)
          (fun M hM ↦ by
            have hM' : M ∈ Comps' := Finset.mem_coe.mp hM
            simp only [hM', ↓reduceDIte]
            exact Finset.mem_coe.mpr (hmatchA M hM')) ?_
        intro M₁ hM₁ M₂ hM₂ heq
        have hM₁' : M₁ ∈ Comps' := hM₁
        have hM₂' : M₂ ∈ Comps' := hM₂
        simp only [hM₁', hM₂', ↓reduceDIte] at heq
        have hx₁₂ : matchX M₁ hM₁' = matchX M₂ hM₂' := by
          have hsym₁ := hm.2 _ _ (hmatchEq M₁ hM₁')
          have hsym₂ := hm.2 _ _ (hmatchEq M₂ hM₂')
          exact Option.some.inj (hsym₁.symm.trans (heq ▸ hsym₂))
        have hx₁M₁ : matchX M₁ hM₁' ∈ M₁ := hmatchX M₁ hM₁'
        have hx₁M₂ : matchX M₁ hM₁' ∈ M₂ := hx₁₂ ▸ hmatchX M₂ hM₂'
        by_contra hne
        exact Finset.disjoint_left.mp (hprops.2.2.1 (hsub hM₁') (hsub hM₂') hne) hx₁M₁ hx₁M₂
      obtain ⟨M₂, hM₂⟩ := hComps₂_ne
      obtain ⟨d₂, hd₂M₂⟩ := (hprops.1 M₂ (Finset.mem_sdiff.mp hM₂).1).1
      have h1_le : Comps₁.card ≤ A₁.card := hall_bound (Finset.filter_subset _ _)
        (fun M hM hd₂M ↦ Finset.disjoint_left.mp
          (hprops.2.2.1 (Finset.mem_filter.mp hM).1 (Finset.mem_sdiff.mp hM₂).1
            (fun heq ↦ (Finset.mem_sdiff.mp hM₂).2 (heq ▸ hM))) hd₂M hd₂M₂)
        ((hprops.1 M₂ (Finset.mem_sdiff.mp hM₂).1).2.1 hd₂M₂)
        (fun y hy d hd hadj ↦ Finset.mem_filter.mpr ⟨hy, d, hd, hadj⟩)
      have h2_le : Comps₂.card ≤ A₂.card := hall_bound Finset.sdiff_subset
        (fun M hM hd₀M ↦ Finset.disjoint_left.mp
          (hprops.2.2.1 (Finset.mem_sdiff.mp hM).1 hM₀
            (fun heq ↦ (Finset.mem_sdiff.mp hM).2 (heq ▸ hM₀_in))) hd₀M hd₀M₀)
        hd₀D
        (fun y hy d hd hadj ↦ Finset.mem_filter.mpr ⟨hy, d, hd, hadj⟩)
      have hA_sum : A₁.card + A₂.card ≤ A.card := by
        rw [← Finset.card_union_of_disjoint hA_disj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have hComps_sum : Comps₂.card + Comps₁.card = Comps.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Comps)
      have hComps_eq : Comps.card = A.card + 1 := hComps_card
      omega
    have hX_le : X.ncard ≤ t := by
      rw [Set.ncard_eq_toFinset_card _ hX_fin]
      have hle_fin : hX_fin.toFinset.card ≤ D.card := by
        have hsub : hX_fin.toFinset ⊆ D.image Sigma.fst := fun v hv ↦ by
          obtain ⟨d, hd, hdv⟩ := (hX_fin.mem_toFinset).mp hv
          exact Finset.mem_image.mpr ⟨d, hd, hdv⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    exact (kappaInvariant_le hX_fin hX_ind hX_conn hX_cov).trans hX_le
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro hadj
      exact G.ne_of_adj hadj (Subsingleton.elim u v)
    have hkappa_le : kappaInvariant G ≤ 1 := by
      have hcov : G.IsVertexCover (openNbhd G (Set.univ : Set V)) := fun _ _ hadj ↦
        False.elim ((bot_adj _ _).mp (hbot ▸ hadj))
      have hind : G.IsIndepSet (Set.univ : Set V) := fun _ _ _ _ _ hadj ↦
        (bot_adj _ _).mp (hbot ▸ hadj)
      have : Nonempty (Set.univ : Set V) := ⟨⟨hconn.nonempty.some, trivial⟩⟩
      have hconn2 : ((G.graphPower 2).induce (Set.univ : Set V)).Connected := by
        refine ⟨fun x y ↦ ?_⟩
        rw [Subtype.ext (Subsingleton.elim x.1 y.1)]
      have hcard : (Set.univ : Set V).ncard = 1 := by
        have : Unique V := ⟨⟨hconn.nonempty.some⟩, fun y ↦ Subsingleton.elim y _⟩
        rw [Set.ncard_univ, Nat.card_unique]
      exact (kappaInvariant_le Set.finite_univ hind hconn2 hcov).trans hcard.le
    exact hkappa_le.trans ht

/-- **Minimal-prime stabilization characterization**: for any finite connected nontrivial graph `G`,
the smallest `t ≥ 1` at which some minimal prime `P` of `I(G)` satisfies `v_P(I(G)^t) = 2 * t - 1`
is precisely `kappaInvariant G`. -/
theorem lem_kappa_min_prime {V k : Type*} [Finite V] [Field k] {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] :
    sInf {t : ℕ | 1 ≤ t ∧ ∃ P ∈ (G.edgeIdeal k).minimalPrimes,
      localVNumber ((G.edgeIdeal k) ^ t) P = 2 * t - 1} = kappaInvariant G := by
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ ∃ P ∈ (G.edgeIdeal k).minimalPrimes,
    localVNumber ((G.edgeIdeal k) ^ t) P = 2 * t - 1}
  obtain ⟨hk1, _⟩ := kappaInvariant_spec hconn
  obtain ⟨C, hCmin, f, hf_hom, hf_deg, hf_col⟩ := lem_kappa_2_witness (k := k) hconn
  have hPmin : coordVarIdeal k C ∈ (G.edgeIdeal k).minimalPrimes :=
    mem_edgeIdeal_minimalPrimes_iff.mpr ⟨C, hCmin, rfl⟩
  have hPpow_ass : coordVarIdeal k C ∈ ((G.edgeIdeal k) ^ (kappaInvariant G)).associatedPrimes :=
    minimalPrimes_subset_associatedPrimes_ideal _
      (mem_edgeIdeal_pow_minimalPrimes_of_mem hk1 hPmin)
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨v₀, hne⟩ := exists_ne u₀
  have hGne : G ≠ ⊥ := by
    intro hbot
    obtain ⟨p⟩ := hconn u₀ v₀
    cases p with
    | nil => exact hne rfl
    | cons hadj _ => exact (bot_adj _ _).mp (hbot ▸ hadj)
  have hlocal_eq : localVNumber ((G.edgeIdeal k) ^ (kappaInvariant G)) (coordVarIdeal k C) =
      2 * kappaInvariant G - 1 := by
    have h1 := localVNumber_le_of_isHomogeneous hf_hom hf_col
    have h2 := two_mul_sub_one_le_localVNumber_edgeIdeal_pow hGne hk1 hPpow_ass
    omega
  have hk_mem : kappaInvariant G ∈ S := ⟨hk1, coordVarIdeal k C, hPmin, hlocal_eq⟩
  refine le_antisymm (Nat.sInf_le hk_mem) (le_csInf ⟨kappaInvariant G, hk_mem⟩ ?_)
  rintro t ⟨ht, P, hPmin', hlocal⟩
  have hPass_pow : P ∈ ((G.edgeIdeal k) ^ t).associatedPrimes :=
    minimalPrimes_subset_associatedPrimes_ideal _ (mem_edgeIdeal_pow_minimalPrimes_of_mem ht hPmin')
  obtain ⟨a, ha_col, ha_deg⟩ :=
    exists_monomial_witness_localVNumber ((isMonomialIdeal_edgeIdeal G).pow t) hPass_pow
  rw [hlocal] at ha_deg
  exact lem_kappa_1 hconn (minimalPrimes_subset_associatedPrimes_ideal _ hPmin') ha_deg ha_col

end MinimalPrimesAndKappa

end Papers.arxiv_2609_09632
