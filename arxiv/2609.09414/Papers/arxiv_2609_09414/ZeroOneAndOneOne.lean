module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Abdollahi, J. Bagherian, F. Jafari, M.
   Khatami, Z. Shokoohi, R. Sobhani, "Existence of regular sets in circulant quartic graphs: a
   complete characterization", arXiv:2609.09414v2, https://arxiv.org/abs/2609.09414v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09414.Tools

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# `(0, 1)`-, `(3, 4)`-, `(1, 1)`-, and `(3, 3)`-Regular Sets in Circulant Quartic Graphs

Formalizes Lemma `\label{lem:11}` and Cases 2 and 9 of Theorem `\label{thm:main}` (with complements
via `\label{ComplementaryRelation}`) of `submission_revised_v7.tex`
(`arXiv:2609.09414v2`).

* **Lemma `\label{lem:11}`**: `isProperRegularSet_one_one_card`,
  `eight_dvd_of_hasProperRegularSet_one_one`.
* **Case 2 (`(0, 1)`, `(3, 4)`)**: `isRegularSet_zero_one_cosetUnion`,
  `hasRegularSet_zero_one_iff`, `hasRegularSet_three_four_iff`.
* **Case 9(ii) (`(1, 1)`, `(3, 3)`, mixed parity)**: `not_hasRegularSet_one_one_of_odd_even`,
  `not_hasRegularSet_three_three_of_odd_even`.
* **Case 9(i) (`(1, 1)`, `(3, 3)`, `k ≡ 1`, `ℓ ≡ 1, 3 mod 8`)**:
  `isRegularSet_one_one_of_mod_eight_three`, `hasRegularSet_one_one_iff_of_mod_eight`,
  `hasRegularSet_three_three_iff_of_mod_eight`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

open scoped Finset BigOperators Pointwise Matrix

/-! ### 1. Lemma `\label{lem:11}`: Cardinality and Divisibility by `8` for `(1, 1)`-Regular Sets -/

section LemmaEleven

private lemma even_card_of_invol {V : Type*} (f : V → V) (S : Finset V)
    (hf : ∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x) : Even S.card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hfxS, hfx_ne, hffx⟩ := hf x hx
      let S' : Finset V := (S.erase (f x)).erase x
      have hx_er : x ∈ S.erase (f x) := Finset.mem_erase.mpr ⟨hfx_ne.symm, hx⟩
      have hS'_ss : S' ⊂ S := (Finset.erase_ssubset hx_er).trans (Finset.erase_ssubset hfxS)
      have hf' : ∀ y ∈ S', f y ∈ S' ∧ f y ≠ y ∧ f (f y) = y := fun y hy ↦ by
        simp only [S', Finset.mem_erase] at hy ⊢
        obtain ⟨hyx, hyfx, hyS⟩ := hy
        obtain ⟨hfyS, hfy_ne, hffy⟩ := hf y hyS
        exact ⟨⟨fun h ↦ hyfx (by rw [← hffy, h]),
          fun h ↦ hyx (by rw [← hffy, h, hffx]), hfyS⟩, hfy_ne, hffy⟩
      have hcard : S.card = S'.card + 2 := by
        rw [← Finset.card_erase_add_one hfxS, ← Finset.card_erase_add_one hx_er]
      obtain ⟨r, hr⟩ := ih S' hS'_ss hf'
      exact ⟨r + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩

/-- **Lemma `\label{lem:11}`**: if `G` is `4`-regular on a finite vertex type `V` and `C : Set V`
is a proper `(1, 1)`-regular set, then `Fintype.card V = 4 * C.ncard`, `Even C.ncard`, and
`8 ∣ Fintype.card V`. -/
theorem isProperRegularSet_one_one_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 4) {C : Set V}
    (hC : G.IsProperRegularSet 1 1 C) :
    Fintype.card V = 4 * C.ncard ∧ Even C.ncard ∧ 8 ∣ Fintype.card V := by
  classical
  have hcardV : Fintype.card V = 4 * C.ncard := by
    have := isProperRegularSet_card_mul_eq_of_regular hreg hC; omega
  let Cfin : Finset V := (Set.toFinite C).toFinset
  have hCcoe : (Cfin : Set V) = C := Set.Finite.coe_toFinset _
  have hex : ∀ c ∈ Cfin, ∃ y, G.neighborFinset c ∩ Cfin = {y} := fun c hc ↦
    Finset.card_eq_one.mp <| by
      simpa only [← Set.ncard_coe_finset, Finset.coe_inter, SimpleGraph.coe_neighborFinset,
        hCcoe] using hC.ncard_inter_mem (hCcoe ▸ hc)
  let f : V → V := fun c ↦ if hc : c ∈ Cfin then Classical.choose (hex c hc) else c
  have hf_spec : ∀ c ∈ Cfin, G.neighborFinset c ∩ Cfin = {f c} := fun c hc ↦ by
    simpa [f, hc] using Classical.choose_spec (hex c hc)
  have hf_invol : ∀ c ∈ Cfin, f c ∈ Cfin ∧ f c ≠ c ∧ f (f c) = c := fun c hc ↦ by
    have hmem_fc : f c ∈ G.neighborFinset c ∩ Cfin :=
      (hf_spec c hc).symm ▸ Finset.mem_singleton_self _
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hmem_fc
    have hmem_c : c ∈ G.neighborFinset (f c) ∩ Cfin :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hmem_fc.1.symm, hc⟩
    rw [hf_spec (f c) hmem_fc.2, Finset.mem_singleton] at hmem_c
    exact ⟨hmem_fc.2, hmem_fc.1.ne.symm, hmem_c.symm⟩
  have hEven : Even C.ncard := by
    rw [← hCcoe, Set.ncard_coe_finset]; exact even_card_of_invol f Cfin hf_invol
  exact ⟨hcardV, hEven, let ⟨r, hr⟩ := hEven; ⟨r, by omega⟩⟩

/-- **Divisibility corollary of Lemma `\label{lem:11}`**: a `4`-regular finite graph admitting a
proper `(1, 1)`-regular set has vertex count divisible by `8`. -/
theorem eight_dvd_of_hasProperRegularSet_one_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 4) (hhas : G.HasProperRegularSet 1 1) :
    8 ∣ Fintype.card V :=
  let ⟨_, hC⟩ := hhas
  (isProperRegularSet_one_one_card hreg hC).2.2

end LemmaEleven

/-! ### 2. Case 2: `(0, 1)`- and `(3, 4)`-Regular Sets -/

section ZeroOneAndThreeFour

private lemma ne_univ_of_notMem' {q : ℕ} {R : Finset (ZMod q)} (x : ZMod q) (hx : x ∉ R) :
    (R : Set (ZMod q)) ≠ Set.univ := fun h ↦
  hx (Finset.mem_coe.mp (h ▸ Set.mem_univ x))

private lemma zmod5_countP_zero_one :
    ∀ a b r : ZMod 5, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
      (if r + a ∈ ({0} : Finset (ZMod 5)) then 1 else 0) +
        (if r + -a ∈ ({0} : Finset (ZMod 5)) then 1 else 0) +
        (if r + b ∈ ({0} : Finset (ZMod 5)) then 1 else 0) +
        (if r + -b ∈ ({0} : Finset (ZMod 5)) then 1 else 0) =
          if r ∈ ({0} : Finset (ZMod 5)) then 0 else 1 := by
  decide

private lemma countP_map_add_four_eq {q : ℕ} (r x₁ x₂ x₃ x₄ : ZMod q) (R : Finset (ZMod q)) :
    (({x₁, x₂, x₃, x₄} : Multiset (ZMod q)).map (r + ·)).countP (· ∈ R) =
      (if r + x₁ ∈ R then 1 else 0) + (if r + x₂ ∈ R then 1 else 0) +
        (if r + x₃ ∈ R then 1 else 0) + (if r + x₄ ∈ R then 1 else 0) := by
  have h : ({x₁, x₂, x₃, x₄} : Multiset (ZMod q)) = x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ x₄ ::ₘ 0 := rfl
  rw [h]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.countP_cons, Multiset.countP_zero,
    zero_add]
  ring

/-- Explicit `(0, 1)`-regular coset-union witness `⟨x ^ 5⟩` in a `4`-regular circulant quartic
graph when `5 ∣ n` and `5` divides none of `k`, `ℓ`, `k - ℓ`, `k + ℓ` (`\label{thm:main}`
Case 2). -/
theorem isRegularSet_zero_one_cosetUnion {n : ℕ} [NeZero n] (h5 : 5 ∣ n) {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : ¬ (5 : ℤ) ∣ k) (hℓ : ¬ (5 : ℤ) ∣ ℓ)
    (hsub : ¬ (5 : ℤ) ∣ k - ℓ) (hadd : ¬ (5 : ℤ) ∣ k + ℓ) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 0 1
      {g : Multiplicative (ZMod n) |
        ZMod.castHom h5 (ZMod 5) g.toAdd ∈ ({0} : Finset (ZMod 5))} := by
  have hne0 {x : ℤ} (hx : ¬ (5 : ℤ) ∣ x) : (x : ZMod 5) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx
  have hkl : (k : ZMod 5) ≠ (ℓ : ZMod 5) := fun h ↦
    hne0 hsub (by rw [Int.cast_sub, sub_eq_zero]; exact h)
  have hkl' : (k : ZMod 5) ≠ -(ℓ : ZMod 5) := fun h ↦
    hne0 hadd (by rw [Int.cast_add, add_eq_zero_iff_eq_neg]; exact h)
  refine isProperRegularSet_cosetUnion h5 hreg ({0} : Finset (ZMod 5)) ⟨0, by simp⟩
    (ne_univ_of_notMem' 1 (by decide)) fun r ↦ ?_
  rw [countP_map_add_four_eq]
  exact zmod5_countP_zero_one (k : ZMod 5) (ℓ : ZMod 5) r (hne0 hk) (hne0 hℓ) hkl hkl'

/-- **Case 2 of `\label{thm:main}`**: a connected `4`-regular circulant quartic graph
`circulantQuarticGraph n k ℓ` admits a `(0, 1)`-regular set if and only if `5 ∣ n` and `5`
divides none of `k`, `ℓ`, `k - ℓ`, and `k + ℓ`. -/
theorem hasRegularSet_zero_one_iff {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hconn : (circulantQuarticGraph n k ℓ).Connected) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 0 1 ↔
      5 ∣ n ∧ ¬ (5 : ℤ) ∣ k ∧ ¬ (5 : ℤ) ∣ ℓ ∧ ¬ (5 : ℤ) ∣ k - ℓ ∧ ¬ (5 : ℤ) ∣ k + ℓ := by
  constructor
  · intro hhas
    have hp5 : Nat.Prime 5 := by decide
    obtain ⟨h5n, heig⟩ := exists_eig_eq_zero_of_hasRegularSet_general (p := 5) (a := 0) (b := 1)
      (c₀ := 1) hp5 (by decide) (by decide) (by decide) hreg hhas
    set α : ℕ := n.factorization 5
    have hα : 0 < α := hp5.factorization_pos_of_dvd (NeZero.ne n) h5n
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((5 ^ α : ℕ) : ℂ))
    have hω : IsPrimitiveRoot ω (5 ^ α) :=
      Complex.isPrimitiveRoot_exp (5 ^ α) (pow_pos hp5.pos α).ne'
    obtain ⟨j, hj1, hj2, hlam⟩ := heig hω
    have hlam' : ((1 : ℤ) : ℂ) + (ω ^ j) ^ k + (ω ^ j) ^ (-k) +
        (ω ^ j) ^ ℓ + (ω ^ j) ^ (-ℓ) = 0 := by simpa using hlam
    have hk_ndvd : ¬ (5 : ℤ) ∣ k := fun hk5 ↦ by
      by_cases hℓ5 : (5 : ℤ) ∣ ℓ
      · have h5_dvd : 5 ∣ Nat.gcd n (Nat.gcd k.natAbs ℓ.natAbs) :=
          Nat.dvd_gcd h5n (Nat.dvd_gcd (Int.natCast_dvd.mp hk5) (Int.natCast_dvd.mp hℓ5))
        rw [circulantQuarticGraph_connected_iff.mp hconn] at h5_dvd
        exact hp5.not_dvd_one h5_dvd
      · exact odd_prime_eig_ne_zero hp5 (by decide) hα hω
          (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hℓ5, hk5⟩)) j hj1 hj2 (by linear_combination hlam')
    have hℓ_ndvd : ¬ (5 : ℤ) ∣ ℓ := fun hℓ5 ↦
      odd_prime_eig_ne_zero hp5 (by decide) hα hω
        (Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hk_ndvd, hℓ5⟩)) j hj1 hj2 hlam'
    have hsub_ndvd : ¬ (5 : ℤ) ∣ k - ℓ := fun hsub ↦
      odd_prime_eig_ne_zero hp5 (by decide) hα hω
        (Or.inr (Or.inr ⟨rfl, rfl, hk_ndvd, hℓ_ndvd,
          Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hsub)⟩)) j hj1 hj2 hlam'
    have hadd_ndvd : ¬ (5 : ℤ) ∣ k + ℓ := fun hadd ↦
      odd_prime_eig_ne_zero hp5 (by decide) hα hω
        (Or.inr (Or.inr ⟨rfl, rfl, hk_ndvd, fun h ↦ hℓ_ndvd (dvd_neg.mp h),
          Int.modEq_iff_dvd.mpr (by rw [show -ℓ - k = -(k + ℓ) by ring]; exact dvd_neg.mpr hadd)⟩))
        j hj1 hj2 (by rw [neg_neg]; linear_combination hlam')
    exact ⟨h5n, hk_ndvd, hℓ_ndvd, hsub_ndvd, hadd_ndvd⟩
  · rintro ⟨h5, hk, hℓ, hsub, hadd⟩
    exact ⟨_, isRegularSet_zero_one_cosetUnion h5 hreg hk hℓ hsub hadd⟩

/-- **Complement of Case 2 (`(3, 4)`-regular sets)**: a connected `4`-regular circulant quartic
graph `circulantQuarticGraph n k ℓ` admits a `(3, 4)`-regular set if and only if `5 ∣ n` and `5`
divides none of `k`, `ℓ`, `k - ℓ`, and `k + ℓ`. -/
theorem hasRegularSet_three_four_iff {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hconn : (circulantQuarticGraph n k ℓ).Connected) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 4 ↔
      5 ∣ n ∧ ¬ (5 : ℤ) ∣ k ∧ ¬ (5 : ℤ) ∣ ℓ ∧ ¬ (5 : ℤ) ∣ k - ℓ ∧ ¬ (5 : ℤ) ∣ k + ℓ := by
  rw [← hasRegularSet_nat_iff_compl hreg (by decide : 0 ≤ 4) (by decide : 1 ≤ 4)]
  exact hasRegularSet_zero_one_iff hreg hconn

end ZeroOneAndThreeFour

/-! ### 3. Shared Coset-Partition and Fourier Helpers for Case 9 -/

section CaseNineHelpers

private lemma isRegularOfDegree_symm {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    (circulantQuarticGraph n ℓ k).IsRegularOfDegree 4 := by
  rw [circulantQuarticGraph_isRegularOfDegree_iff] at hreg ⊢
  have hfin : circulantQuarticFinset n ℓ k = circulantQuarticFinset n k ℓ := by
    ext g; simp only [mem_circulantQuarticFinset]; tauto
  rwa [hfin]

private lemma mem_cosetSlice_iff_mod {n m : ℕ} [NeZero n] (hm : m ∣ n)
    (h : Fin m) (C : Finset (Multiplicative (ZMod n))) (g : Multiplicative (ZMod n)) :
    g ∈ cosetSlice n m h C ↔ g ∈ C ∧ g.toAdd.val % m = (h : ℕ) := by
  rw [mem_cosetSlice]
  refine and_congr_right fun _ ↦ ?_
  have hg : g = circulantGen n (g.toAdd.val : ℤ) := by
    rw [circulantGen_def, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  conv_lhs => rw [hg]
  rw [mem_leftCoset_circulantSubgroup_iff hm]
  have hhlt : (h : ℕ) < m := h.isLt
  constructor
  · rintro ⟨q, hq⟩
    have hmod : ((g.toAdd.val : ℤ) % (m : ℤ)) = (h : ℤ) := by
      rw [show (g.toAdd.val : ℤ) = (m : ℤ) * q + (h : ℤ) by linarith,
        Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hhlt)]
    exact_mod_cast (by simpa [Int.natCast_emod] using hmod : ((g.toAdd.val % m : ℕ) : ℤ) = h)
  · intro hmod
    exact ⟨(g.toAdd.val / m : ℕ), by have := Nat.div_add_mod g.toAdd.val m; omega⟩

private lemma cosetCount_eq_mul_of_fourier {n m m₁ q : ℕ} [NeZero n] (hm₁ : 0 < m₁) (hq : 0 < q)
    (hm_eq : m₁ * q = m) (hdiv : m ∣ n) {ω : ℂ} (hω : IsPrimitiveRoot ω m)
    (C : Finset (Multiplicative (ZMod n)))
    (hspec : ∀ j : Fin m, fourierHat n m C ω j = 0 ∨ (ω ^ (j : ℕ)) ^ m₁ = 1)
    (d : Fin m₁) :
    cosetCount n m₁ C d = q * cosetCount n m C ⟨d.1, by nlinarith [d.isLt]⟩ := by
  classical
  have hm0 : 0 < m := hm_eq ▸ mul_pos hm₁ hq
  have hm₁_dvd_n : m₁ ∣ n := Nat.dvd_trans ⟨q, hm_eq.symm⟩ hdiv
  let slice : Fin q → Finset (Multiplicative (ZMod n)) :=
    fun t ↦ cosetSlice n m ⟨m₁ * t.1 + d.1, by rw [← hm_eq]; nlinarith [t.isLt, d.isLt]⟩ C
  have hpart : cosetSlice n m₁ d C = Finset.univ.biUnion slice := by
    ext g
    rw [mem_cosetSlice_iff_mod hm₁_dvd_n d C g, Finset.mem_biUnion]
    have hmod2 : (g.toAdd.val % m) % m₁ = g.toAdd.val % m₁ :=
      Nat.mod_mod_of_dvd _ ⟨q, hm_eq.symm⟩
    constructor
    · rintro ⟨hgC, hmod⟩
      refine ⟨⟨(g.toAdd.val % m) / m₁,
        Nat.div_lt_of_lt_mul (by rw [hm_eq]; exact Nat.mod_lt _ hm0)⟩, Finset.mem_univ _, ?_⟩
      rw [mem_cosetSlice_iff_mod hdiv]
      exact ⟨hgC, by
        have := Nat.div_add_mod (g.toAdd.val % m) m₁
        change g.toAdd.val % m = m₁ * ((g.toAdd.val % m) / m₁) + d.1; omega⟩
    · rintro ⟨t, _, hgt⟩
      rw [mem_cosetSlice_iff_mod hdiv] at hgt
      exact ⟨hgt.1, by rw [← hmod2, hgt.2, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]⟩
  have hmod_eq (h : Fin m) :
      cosetCount n m C h =
        cosetCount n m C ⟨(h : ℕ) % m₁, by nlinarith [Nat.mod_lt (h : ℕ) hm₁]⟩ := by
    let h' : Fin m := ⟨(h : ℕ) % m₁, by nlinarith [Nat.mod_lt (h : ℕ) hm₁]⟩
    have hsum_eq :
        ∑ j : Fin m, fourierHat n m C ω j * (ω ^ (j : ℕ)) ^ (-(h : ℤ)) =
          ∑ j : Fin m, fourierHat n m C ω j * (ω ^ (j : ℕ)) ^ (-(h' : ℤ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hspec j with hj0 | hpow
      · simp [hj0]
      · have hz_ne : ω ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (hω.ne_zero hm0.ne')
        have hz_zpow : (ω ^ (j : ℕ)) ^ (m₁ : ℤ) = 1 := by exact_mod_cast hpow
        have hnat : ((h : ℕ) : ℤ) = (m₁ : ℤ) * ((h : ℕ) / m₁ : ℕ) + ((h' : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod (h : ℕ) m₁).symm
        rw [show -(h : ℤ) = -(h' : ℤ) + (m₁ : ℤ) * (-(((h : ℕ) / m₁ : ℕ) : ℤ)) by linarith,
          zpow_add₀ hz_ne, zpow_mul, hz_zpow, one_zpow, mul_one]
    have hmul_c : ((m : ℕ) : ℂ) * (cosetCount n m C h : ℂ) =
        ((m : ℕ) : ℂ) * (cosetCount n m C h' : ℂ) :=
      (fourier_inversion_cosetCount hm0 hω C h).symm.trans
        (hsum_eq.trans (fourier_inversion_cosetCount hm0 hω C h'))
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm0.ne') hmul_c
  rw [cosetCount_def, hpart, Finset.card_biUnion]
  · calc ∑ t : Fin q, (slice t).card
        = ∑ _t : Fin q, cosetCount n m C ⟨d.1, by nlinarith [d.isLt]⟩ := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hm1d : (m₁ * t.1 + d.1) % m₁ = d.1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
          simpa [slice, cosetCount_def, hm1d] using
            hmod_eq ⟨m₁ * t.1 + d.1, by rw [← hm_eq]; nlinarith [t.isLt, d.isLt]⟩
      _ = q * cosetCount n m C ⟨d.1, by nlinarith [d.isLt]⟩ := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ hne <| Fin.ext ?_
    rw [mem_cosetSlice_iff_mod hdiv] at hg₁ hg₂
    have heq : m₁ * t₁.1 + d.1 = m₁ * t₂.1 + d.1 := hg₁.2.symm.trans hg₂.2
    exact Nat.eq_of_mul_eq_mul_left hm₁ (by omega)

private lemma dvd_of_zpow_mul_eq_one {α s c j : ℕ} {x : ℤ} {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 ^ α)) (hc0 : (c : ℤ) ≠ 0)
    (hpow : c * 2 ^ (α - s) = 2 ^ α) (hx : Odd x) (h1 : ω ^ ((j : ℤ) * x * c) = 1) :
    2 ^ (α - s) ∣ j := by
  have hdvd := (hω.zpow_eq_one_iff_dvd _).mp h1
  have hcz : ((2 ^ α : ℕ) : ℤ) = (c : ℤ) * ((2 ^ (α - s) : ℕ) : ℤ) := by
    exact_mod_cast hpow.symm
  rw [hcz, mul_comm ((j : ℤ) * x) c] at hdvd
  have hdvd' := (mul_dvd_mul_iff_left hc0).mp hdvd
  have h2x : IsCoprime (2 : ℤ) x := by rcases hx with ⟨r, hr⟩; exact ⟨-r, 1, by linarith⟩
  have h2p : IsCoprime ((2 : ℤ) ^ (α - s)) x := h2x.pow_left
  exact Int.natCast_dvd_natCast.mp
    ((by exact_mod_cast h2p : IsCoprime _ x).dvd_of_dvd_mul_right hdvd')

end CaseNineHelpers

/-! ### 4. Case 9(ii): Nonexistence of `(1, 1)`- and `(3, 3)`-Regular Sets for Mixed Parity -/

section CaseNineTwo

private lemma not_hasRegularSet_one_one_of_odd_even_aux {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : Odd k) (hℓ : Even ℓ) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 1 := by
  rintro ⟨C, hC⟩
  classical
  obtain ⟨hcard_eq, _, h8_card⟩ := isProperRegularSet_one_one_card hreg hC
  rw [Fintype.card_multiplicative, ZMod.card] at hcard_eq h8_card
  let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) = C := Set.Finite.coe_toFinset _
  have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 1
      (Cfin : Set (Multiplicative (ZMod n))) := by rwa [hCcoe]
  have hC_card : 4 * Cfin.card = n := by
    rw [← Set.ncard_coe_finset Cfin, hCcoe]; exact hcard_eq.symm
  set α : ℕ := n.factorization 2
  have hα3 : 3 ≤ α := (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne n)).mp
    (by simpa using h8_card)
  have h2α_pos : 0 < 2 ^ α := pow_pos (by decide) α
  have h2α_dvd : 2 ^ α ∣ n := Nat.ordProj_dvd n 2
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 ^ α : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (2 ^ α) := Complex.isPrimitiveRoot_exp (2 ^ α) h2α_pos.ne'
  have hpow2 : 2 * 2 ^ (α - 1) = 2 ^ α := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ α)]
  have hspec : ∀ j : Fin (2 ^ α),
      fourierHat n (2 ^ α) Cfin ω j = 0 ∨ (ω ^ (j : ℕ)) ^ 2 = 1 := by
    intro j
    by_cases hj0 : (j : ℕ) = 0
    · exact Or.inr (by simp [hj0])
    · by_cases hj_half : (j : ℕ) = 2 ^ (α - 1)
      · exact Or.inr (by rw [hj_half, ← pow_mul, mul_comm, hpow2, hω.pow_eq_one])
      · refine Or.inl ((mul_eq_zero.mp (fourier_mul_quartic_eq_zero h2α_pos h2α_dvd hreg hCfin
            hω j hj0)).resolve_left fun hzero ↦ ?_)
        let z : ℂ := ω ^ (j : ℕ)
        have hz_ne : z ≠ 0 := pow_ne_zero _ (hω.ne_zero h2α_pos.ne')
        let u : ℂ := z ^ k; let v : ℂ := z ^ ℓ
        have hsum0 : u + u⁻¹ + v + v⁻¹ = 0 := by simpa [z, u, v, zpow_neg] using hzero
        have hfact : (u + v) * (u * v + 1) = 0 := by
          have hu_ne : u ≠ 0 := zpow_ne_zero _ hz_ne
          have hv_ne : v ≠ 0 := zpow_ne_zero _ hz_ne
          calc (u + v) * (u * v + 1) = u * v * (u + u⁻¹ + v + v⁻¹) := by
                field_simp [hu_ne, hv_ne]; ring
            _ = 0 := by rw [hsum0, mul_zero]
        have hneg1 : ∃ m : ℤ, Odd m ∧ z ^ m = -1 := by
          rcases mul_eq_zero.mp hfact with huv | huv1
          · exact ⟨k - ℓ, hk.sub_even hℓ, by
              rw [zpow_sub₀ hz_ne]; exact (div_eq_iff (zpow_ne_zero _ hz_ne)).mpr
                (by linear_combination huv)⟩
          · exact ⟨k + ℓ, hk.add_even hℓ, by
              rw [zpow_add₀ hz_ne]; exact eq_neg_of_add_eq_zero_left huv1⟩
        obtain ⟨m, hm_odd, hm_eq⟩ := hneg1
        have hpow1 : ω ^ ((j : ℤ) * m * (2 : ℕ)) = 1 := by
          rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
          calc ((ω ^ (j : ℕ)) ^ m) ^ 2 = (-1 : ℂ) ^ 2 := by rw [← hm_eq]
            _ = 1 := by norm_num
        obtain ⟨q, hq⟩ := dvd_of_zpow_mul_eq_one hω (by decide) hpow2 hm_odd hpow1
        have hj_lt : (j : ℕ) < 2 * 2 ^ (α - 1) := hpow2.symm ▸ j.isLt
        have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        have hq1 : q = 1 := by nlinarith [pow_pos (by decide : 0 < 2) (α - 1)]
        exact hj_half (by rw [hq, hq1, mul_one])
  have hmul_c := cosetCount_eq_mul_of_fourier (by decide : 0 < 2) (pow_pos (by decide) (α - 1))
    hpow2 h2α_dvd hω Cfin hspec
  have hsum_coset := sum_cosetCount (by decide : 0 < 2) (by omega : 2 ∣ n) Cfin
  rw [Fin.sum_univ_two, hmul_c 0, hmul_c 1] at hsum_coset
  simp only [Fin.val_zero, Fin.val_one] at hsum_coset
  have h2α1_eq : 4 * 2 ^ (α - 1) = 2 ^ (α + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (α - 1) = α + 1 by omega]
  refine Nat.pow_succ_factorization_not_dvd (NeZero.ne n) Nat.prime_two
    ⟨cosetCount n (2 ^ α) Cfin ⟨0, h2α_pos⟩ + cosetCount n (2 ^ α) Cfin ⟨1, by omega⟩, ?_⟩
  conv_lhs => rw [← hC_card, ← hsum_coset]
  rw [← h2α1_eq]; ring

/-- **Case 9(ii) of `\label{thm:main}`**: a `4`-regular circulant quartic graph with one jump
odd and the other even contains no `(1, 1)`-regular set. -/
theorem not_hasRegularSet_one_one_of_odd_even {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hpar : (Odd k ∧ Even ℓ) ∨ (Even k ∧ Odd ℓ)) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 1 := by
  rcases hpar with ⟨hk, hℓ⟩ | ⟨hk, hℓ⟩
  · exact not_hasRegularSet_one_one_of_odd_even_aux hreg hk hℓ
  · rw [circulantQuarticGraph_symm_params]
    exact not_hasRegularSet_one_one_of_odd_even_aux (isRegularOfDegree_symm hreg) hℓ hk

/-- **Complement of Case 9(ii) (`(3, 3)`-regular sets)**: a `4`-regular circulant quartic graph
with one jump odd and the other even contains no `(3, 3)`-regular set. -/
theorem not_hasRegularSet_three_three_of_odd_even {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hpar : (Odd k ∧ Even ℓ) ∨ (Even k ∧ Odd ℓ)) :
    ¬ (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 3 := by
  rw [← hasRegularSet_nat_iff_compl hreg (by decide : 1 ≤ 4) (by decide : 1 ≤ 4)]
  exact not_hasRegularSet_one_one_of_odd_even hreg hpar

end CaseNineTwo

/-! ### 5. Case 9(i): Complete Characterization of `(1, 1)`- and `(3, 3)`-Regular Sets -/

section CaseNineOne

private lemma zmod8_intCast_of_emod {x r : ℤ} (h : x % (8 : ℕ) = r) :
    (x : ZMod 8) = (r : ZMod 8) := by
  rw [← ZMod.intCast_mod x 8, h]

/-- Explicit `(1, 1)`-regular coset-union witness for `8 ∣ n`, `k % 8 = 1`, and `ℓ % 8 = 3`
(`\label{thm:main}` Case 9(i)). -/
theorem isRegularSet_one_one_of_mod_eight_three {n : ℕ} [NeZero n] (h8 : 8 ∣ n) {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 8 = 1) (hℓ : ℓ % 8 = 3) :
    (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 1
      {g : Multiplicative (ZMod n) |
        ZMod.castHom h8 (ZMod 8) g.toAdd ∈ ({0, 1} : Finset (ZMod 8))} := by
  refine isProperRegularSet_cosetUnion h8 hreg ({0, 1} : Finset (ZMod 8)) ⟨0, by simp⟩
    (ne_univ_of_notMem' 2 (by decide)) fun r ↦ ?_
  rw [countP_map_add_four_eq, show (k : ZMod 8) = 1 by simpa using zmod8_intCast_of_emod hk,
    show (ℓ : ZMod 8) = 3 by simpa using zmod8_intCast_of_emod hℓ]
  fin_cases r <;> decide

private lemma not_two_pow_dvd_diff_of_one_one {n k ℓ : ℕ} [NeZero n]
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 8 = 1) (hℓ : ℓ % 8 = 1)
    (hhas : (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 1) :
    ¬ ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣ (k : ℤ) - ℓ := by
  classical
  intro hdvd_diff
  obtain ⟨C, hC⟩ := hhas
  obtain ⟨_, _, h8_card⟩ := isProperRegularSet_one_one_card hreg hC
  rw [Fintype.card_multiplicative, ZMod.card] at h8_card
  let Cfin : Finset (Multiplicative (ZMod n)) := (Set.toFinite C).toFinset
  have hCcoe : (Cfin : Set (Multiplicative (ZMod n))) = C := Set.Finite.coe_toFinset _
  have hCfin : (circulantQuarticGraph n k ℓ).IsProperRegularSet 1 1
      (Cfin : Set (Multiplicative (ZMod n))) := by rwa [hCcoe]
  set α : ℕ := n.factorization 2
  have hα3 : 3 ≤ α := (Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne n)).mp
    (by simpa using h8_card)
  have h2α_pos : 0 < 2 ^ α := pow_pos (by decide) α
  have h2α_dvd : 2 ^ α ∣ n := Nat.ordProj_dvd n 2
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 ^ α : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (2 ^ α) := Complex.isPrimitiveRoot_exp (2 ^ α) h2α_pos.ne'
  have hpow4 : 4 * 2 ^ (α - 2) = 2 ^ α := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (α - 2) = α by omega]
  have hspec : ∀ j : Fin (2 ^ α),
      fourierHat n (2 ^ α) Cfin ω j = 0 ∨ (ω ^ (j : ℕ)) ^ 4 = 1 := by
    intro j
    by_cases hj0 : (j : ℕ) = 0
    · exact Or.inr (by simp [hj0])
    · by_cases hj1 : (j : ℕ) = 2 ^ (α - 2)
      · exact Or.inr (by rw [hj1, ← pow_mul, mul_comm, hpow4, hω.pow_eq_one])
      · by_cases hj3 : (j : ℕ) = 3 * 2 ^ (α - 2)
        · exact Or.inr (by
            rw [hj3, ← pow_mul, show 3 * 2 ^ (α - 2) * 4 = 3 * (4 * 2 ^ (α - 2)) by ring,
              hpow4, mul_comm 3, pow_mul, hω.pow_eq_one, one_pow])
        · refine Or.inl ((mul_eq_zero.mp (fourier_mul_quartic_eq_zero h2α_pos h2α_dvd hreg hCfin
              hω j hj0)).resolve_left fun hzero ↦ ?_)
          let z : ℂ := ω ^ (j : ℕ)
          have hz_ne : z ≠ 0 := pow_ne_zero _ (hω.ne_zero h2α_pos.ne')
          have hz_pow : z ^ ((2 ^ α : ℕ) : ℤ) = 1 := by
            rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
          have hz_kl : z ^ (ℓ : ℤ) = z ^ (k : ℤ) := by
            obtain ⟨q, hq⟩ := hdvd_diff
            rw [show (ℓ : ℤ) = (k : ℤ) + ((2 ^ α : ℕ) : ℤ) * (-q) by linarith,
              zpow_add₀ hz_ne, zpow_mul, hz_pow, one_zpow, mul_one]
          let u : ℂ := z ^ (k : ℤ)
          have hu_ne : u ≠ 0 := zpow_ne_zero _ hz_ne
          have hsum0 : u + u⁻¹ = 0 := by
            have hzero' : (0 : ℂ) + u + u⁻¹ + u + u⁻¹ = 0 := by
              simpa [z, u, hz_kl, zpow_neg] using hzero
            exact (mul_eq_zero.mp (by linear_combination hzero' : 2 * (u + u⁻¹) = 0)).resolve_left
              (by norm_num)
          have hu2 : u ^ 2 = -1 := by
            calc u ^ 2 = u * (u + u⁻¹) - 1 := by field_simp [hu_ne]; ring
              _ = -1 := by rw [hsum0, mul_zero, zero_sub]
          have hpow1 : ω ^ ((j : ℤ) * (k : ℤ) * (4 : ℕ)) = 1 := by
            rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
            calc ((ω ^ (j : ℕ)) ^ (k : ℤ)) ^ 4 = (u ^ 2) ^ 2 := by dsimp [u, z]; ring
              _ = 1 := by rw [hu2]; norm_num
          obtain ⟨q, hq⟩ := dvd_of_zpow_mul_eq_one hω (by decide) hpow4
            (Int.odd_iff.mpr (by omega)) hpow1
          have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
          have hj_lt : (j : ℕ) < 4 * 2 ^ (α - 2) := hpow4.symm ▸ j.isLt
          have h2_pos : 0 < 2 ^ (α - 2) := pow_pos (by decide) (α - 2)
          have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 := by
            have : 1 ≤ q := by nlinarith
            have : q < 4 := by nlinarith
            omega
          rcases hq_cases with rfl | rfl | rfl
          · exact hj1 (by omega)
          · have h2j : 2 * (j : ℕ) = 2 ^ α := by rw [hq, ← hpow4]; ring
            have hu2_one : u ^ 2 = 1 := by
              have hsq : u ^ 2 = (ω ^ (2 * (j : ℕ))) ^ (k : ℤ) := by
                dsimp only [u, z]
                rw [← zpow_natCast _ 2, ← zpow_natCast ω (j : ℕ), ← zpow_mul, ← zpow_mul,
                  ← zpow_natCast ω (2 * (j : ℕ)), ← zpow_mul]
                congr 1; push_cast; ring
              rw [hsq, h2j, hω.pow_eq_one, one_zpow]
            rw [hu2_one] at hu2; norm_num at hu2
          · exact hj3 (by rw [hq, mul_comm])
  have hcoset4 := cosetCount_eq_mul_of_fourier (by decide : 0 < 4) (pow_pos (by decide) (α - 2))
    hpow4 h2α_dvd hω Cfin hspec
  let S := circulantQuarticFinset n k ℓ
  have hcard4 : S.card = 4 := circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have h1 : (1 : Multiplicative (ZMod n)) ∉ S :=
    one_notMem_circulantQuarticFinset_of_card_eq_four hcard4
  have hC' : (SimpleGraph.mulCayley (S : Set (Multiplicative (ZMod n)))).IsProperRegularSet
      1 1 (Cfin : Set (Multiplicative (ZMod n))) := by
    simpa [S, circulantQuarticGraph_def, circulantQuarticSet_def] using hCfin
  have h4n : 4 ∣ n := by omega
  have hrow0 := congrFun (circulant_cosetShiftCoeff_mulVec (by decide : 0 < 4) h4n
    h1 (fun _ hs ↦ inv_mem_circulantQuarticFinset hs) hC') 0
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, Fin.sum_univ_four] at hrow0
  rw [show (0 - 0 : Fin 4) = 0 from rfl, show (0 - 1 : Fin 4) = 3 from rfl,
    show (0 - 2 : Fin 4) = 2 from rfl, show (0 - 3 : Fin 4) = 1 from rfl] at hrow0
  have hne_kl : circulantGen n k ≠ circulantGen n ℓ := fun h ↦
    (circulantQuarticFinset_card_eq_four_iff.mp hcard4).2.2.1 ((circulantGen_eq_iff_dvd n k ℓ).mp h)
  have hne_nkl : circulantGen n (-k) ≠ circulantGen n (-ℓ) := fun h ↦ hne_kl <| by
    simpa [circulantGen_neg] using h
  have hmem_S (d : Fin 4) (g : Multiplicative (ZMod n)) :
      g ∈ cosetSlice n 4 d S ↔
        (g = circulantGen n k ∨ g = circulantGen n ℓ) ∧ (d : ℕ) = 1 ∨
        (g = circulantGen n (-k) ∨ g = circulantGen n (-ℓ)) ∧ (d : ℕ) = 3 := by
    have hdlt : (d : ℕ) < 4 := d.isLt
    rw [mem_cosetSlice]
    dsimp only [S]
    rw [mem_circulantQuarticFinset]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hg⟩ <;>
        rw [mem_leftCoset_circulantSubgroup_iff h4n, Int.dvd_iff_emod_eq_zero] at hg
      · exact Or.inl ⟨Or.inl rfl, by omega⟩
      · exact Or.inr ⟨Or.inl rfl, by omega⟩
      · exact Or.inl ⟨Or.inr rfl, by omega⟩
      · exact Or.inr ⟨Or.inr rfl, by omega⟩
    · rintro (⟨rfl | rfl, hd⟩ | ⟨rfl | rfl, hd⟩) <;>
        exact ⟨by simp, (mem_leftCoset_circulantSubgroup_iff h4n).mpr
          (Int.dvd_iff_emod_eq_zero.mpr (by omega))⟩
  have hslice0 : cosetSlice n 4 0 S = ∅ := by ext g; simp [hmem_S 0 g]
  have hslice2 : cosetSlice n 4 2 S = ∅ := by ext g; simp [hmem_S 2 g]
  have hslice1 : cosetSlice n 4 1 S = {circulantGen n k, circulantGen n ℓ} := by
    ext g; simp [hmem_S 1 g]
  have hslice3 : cosetSlice n 4 3 S = {circulantGen n (-k), circulantGen n (-ℓ)} := by
    ext g; simp [hmem_S 3 g]
  have hsc1 : cosetShiftCoeff n 4 S 1 1 1 = 2 := by
    simp only [cosetShiftCoeff_def, cosetCount_def, hslice1, Finset.card_pair hne_kl]; norm_num
  have hsc3 : cosetShiftCoeff n 4 S 1 1 3 = 2 := by
    simp only [cosetShiftCoeff_def, cosetCount_def, hslice3, Finset.card_pair hne_nkl]; norm_num
  have heq_n : 8 * cosetCount n 4 Cfin 1 + 8 * cosetCount n 4 Cfin 3 = n := by
    rw [hsc1, hsc3] at hrow0
    have hq : (2 : ℚ) * (cosetCount n 4 Cfin 1 : ℚ) + (2 : ℚ) * (cosetCount n 4 Cfin 3 : ℚ) =
        (n : ℚ) / 4 := by
      simpa [cosetShiftCoeff_def, cosetCount_def, hslice0, hslice2] using hrow0
    exact_mod_cast (by linear_combination 4 * hq :
      (8 : ℚ) * (cosetCount n 4 Cfin 1 : ℚ) + (8 : ℚ) * (cosetCount n 4 Cfin 3 : ℚ) = n)
  rw [hcoset4 1, hcoset4 3] at heq_n
  simp only [show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl] at heq_n
  refine Nat.pow_succ_factorization_not_dvd (NeZero.ne n) Nat.prime_two
    ⟨cosetCount n (2 ^ α) Cfin ⟨1, by omega⟩ + cosetCount n (2 ^ α) Cfin ⟨3, by omega⟩, ?_⟩
  have h2α1_eq : 8 * 2 ^ (α - 2) = 2 ^ (α + 1) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (α - 2) = α + 1 by omega]
  conv_lhs => rw [← heq_n]
  rw [← h2α1_eq]; ring

private lemma gcd_eight_eq_four_of_not_two_pow_dvd {m x : ℕ} (hm : 0 < m)
    (hndvd : ¬ 2 ^ (8 * m).factorization 2 ∣ x) :
    Nat.gcd (8 * m) x = Nat.gcd (4 * m) x := by
  have h8m0 : 8 * m ≠ 0 := by omega
  have h4m0 : 4 * m ≠ 0 := by omega
  have hx0 : x ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left h8m0) (Nat.gcd_ne_zero_left h4m0)
    fun p ↦ ?_
  rw [Nat.factorization_gcd h8m0 hx0, Nat.factorization_gcd h4m0 hx0]
  have h8_eq : 8 * m = 2 * (4 * m) := by ring
  by_cases hp2 : p = 2
  · subst hp2
    have hx_lt : x.factorization 2 < (8 * m).factorization 2 := by
      by_contra hle
      exact hndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hx0).mpr (by omega))
    have hfac_8 : (8 * m).factorization 2 = (4 * m).factorization 2 + 1 := by
      rw [h8_eq, Nat.factorization_mul (by decide) h4m0, Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_same, add_comm]
    change min ((8 * m).factorization 2) (x.factorization 2) =
      min ((4 * m).factorization 2) (x.factorization 2)
    omega
  · have h2p : (2 : ℕ).factorization p = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply]; simp [Ne.symm hp2]
    simp only [Finsupp.inf_apply, h8_eq, Nat.factorization_mul (by decide : 2 ≠ 0) h4m0,
      Finsupp.add_apply, h2p, zero_add]

private lemma zmod_val_add_nat_lt {N a : ℕ} (ha : a < N) (r : ZMod N) :
    (r + (a : ZMod N)).val = if r.val + a < N then r.val + a else r.val + a - N := by
  have : NeZero N := ⟨by omega⟩
  have hr := ZMod.val_lt r
  rw [ZMod.val_add, ZMod.val_natCast_of_lt ha]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma zmod_two_pow_add_val_lt {D : ℕ} (hD8 : 8 ≤ D) (hD4 : D % 4 = 0)
    (r : ZMod (2 * D)) :
    (if (r + 1).val < D ∧ ((r + 1).val % 4 = 0 ∨ (r + 1).val % 4 = 1) then 1 else 0) +
      (if (r + (-1)).val < D ∧ ((r + (-1)).val % 4 = 0 ∨ (r + (-1)).val % 4 = 1)
        then 1 else 0) +
      (if (r + (1 + (D : ZMod (2 * D)))).val < D ∧
          ((r + (1 + (D : ZMod (2 * D)))).val % 4 = 0 ∨
            (r + (1 + (D : ZMod (2 * D)))).val % 4 = 1) then 1 else 0) +
      (if (r + (-1 + (D : ZMod (2 * D)))).val < D ∧
          ((r + (-1 + (D : ZMod (2 * D)))).val % 4 = 0 ∨
            (r + (-1 + (D : ZMod (2 * D)))).val % 4 = 1) then 1 else 0) = 1 := by
  have : NeZero (2 * D) := ⟨by omega⟩
  have hvlt : r.val < 2 * D := ZMod.val_lt r
  have hcm1 : (-1 : ZMod (2 * D)) = ((2 * D - 1 : ℕ) : ZMod (2 * D)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * D), Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hc1D : (1 : ZMod (2 * D)) + (D : ZMod (2 * D)) = ((D + 1 : ℕ) : ZMod (2 * D)) := by
    push_cast; ring
  have hcm1D : (-1 : ZMod (2 * D)) + (D : ZMod (2 * D)) = ((D - 1 : ℕ) : ZMod (2 * D)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]; ring
  rw [show (r + 1).val = if r.val + 1 < 2 * D then r.val + 1 else r.val + 1 - 2 * D by
        simpa using zmod_val_add_nat_lt (N := 2 * D) (a := 1) (by omega) r,
    show (r + (-1)).val = if r.val + (2 * D - 1) < 2 * D then r.val + (2 * D - 1)
        else r.val + (2 * D - 1) - 2 * D by rw [hcm1]; exact zmod_val_add_nat_lt (by omega) r,
    show (r + (1 + (D : ZMod (2 * D)))).val = if r.val + (D + 1) < 2 * D then r.val + (D + 1)
        else r.val + (D + 1) - 2 * D by rw [hc1D]; exact zmod_val_add_nat_lt (by omega) r,
    show (r + (-1 + (D : ZMod (2 * D)))).val = if r.val + (D - 1) < 2 * D then r.val + (D - 1)
        else r.val + (D - 1) - 2 * D by rw [hcm1D]; exact zmod_val_add_nat_lt (by omega) r]
  split_ifs <;> omega

private lemma isRegularSet_one_one_of_gcd_eq {n k ℓ : ℕ} [NeZero n]
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 8 = 1) (hℓ : ℓ % 8 = 1) {m : ℕ} (hn : n = 8 * m)
    (hgcd : Nat.gcd (8 * m) (Int.natAbs ((k : ℤ) - ℓ)) =
      Nat.gcd (4 * m) (Int.natAbs ((k : ℤ) - ℓ))) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 1 := by
  set x : ℕ := Int.natAbs ((k : ℤ) - ℓ)
  have hcard4 : (circulantQuarticFinset n k ℓ).card = 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mp hreg
  have hndvd_n : ¬ ((n : ℤ) ∣ (k : ℤ) - ℓ) :=
    (circulantQuarticFinset_card_eq_four_iff.mp hcard4).2.2.1
  have hx0 : x ≠ 0 := fun h0 ↦ hndvd_n (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
  have h8x : 8 ∣ x := Int.natCast_dvd.mp (by omega : (8 : ℤ) ∣ (k : ℤ) - ℓ)
  set d : ℕ := x.factorization 2
  set α : ℕ := n.factorization 2
  have hd3 : 3 ≤ d := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mp (by simpa using h8x)
  have h2d_dvd : 2 ^ d ∣ x := Nat.ordProj_dvd x 2
  have h2d1_ndvd : ¬ 2 ^ (d + 1) ∣ x := Nat.pow_succ_factorization_not_dvd hx0 Nat.prime_two
  have h2α_dvd : 2 ^ α ∣ n := Nat.ordProj_dvd n 2
  have hd_lt_α : d < α := by
    by_contra hle
    have h2α_dvd_gcd : 2 ^ α ∣ Nat.gcd (8 * m) x :=
      Nat.dvd_gcd (hn ▸ h2α_dvd) ((Nat.pow_dvd_pow 2 (by omega : α ≤ d)).trans h2d_dvd)
    rw [hgcd] at h2α_dvd_gcd
    have h2α1_dvd_n : 2 ^ (α + 1) ∣ n := by
      rw [hn, pow_succ', show 8 * m = 2 * (4 * m) by ring]
      exact Nat.mul_dvd_mul_left 2 (h2α_dvd_gcd.trans (Nat.gcd_dvd_left _ _))
    exact Nat.pow_succ_factorization_not_dvd (NeZero.ne n) Nat.prime_two h2α1_dvd_n
  set D : ℕ := 2 ^ d
  set q : ℕ := 2 * D
  have hq_eq : q = 2 ^ (d + 1) := by dsimp [q, D]; ring
  have hq_dvd : q ∣ n := hq_eq ▸ (Nat.pow_dvd_pow 2 (by omega : d + 1 ≤ α)).trans h2α_dvd
  have hD8 : 8 ≤ D := (by norm_num : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) hd3)
  have hD4 : D % 4 = 0 := by
    obtain ⟨s, hs⟩ : 4 ∣ D := (by decide : 4 ∣ 2 ^ 3).trans (Nat.pow_dvd_pow 2 hd3); omega
  have : NeZero q := ⟨by omega⟩
  have hD_neg : -(D : ZMod q) = (D : ZMod q) := neg_eq_of_add_eq_zero_left <| by
    rw [← Nat.cast_add, show D + D = q by dsimp [q]; ring, ZMod.natCast_self]
  have hx_mod : (x : ZMod q) = (D : ZMod q) := by
    obtain ⟨t, ht⟩ := h2d_dvd
    set s := t / 2
    have ht_odd : t % 2 = 1 := Nat.mod_two_ne_zero.mp fun h0 ↦
      h2d1_ndvd ⟨s, by rw [ht, show t = 2 * s by omega, pow_succ']; ring⟩
    have hcast : x = q * s + D := by
      dsimp only [q, D] at ht ⊢; rw [ht, show t = 2 * s + 1 by omega]; ring
    rw [hcast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hℓ_eq : ((ℓ : ℤ) : ZMod q) = ((k : ℤ) : ZMod q) + (D : ZMod q) := by
    have hdiff : ((k : ℤ) : ZMod q) - ((ℓ : ℤ) : ZMod q) = (D : ZMod q) := by
      rcases Int.natAbs_eq ((k : ℤ) - ℓ) with h | h
      · rw [← Int.cast_sub, h, Int.cast_natCast, hx_mod]
      · rw [← Int.cast_sub, h, Int.cast_neg, Int.cast_natCast, hx_mod, hD_neg]
    linear_combination -hdiff + hD_neg
  have hk_cop : Nat.Coprime k q := hq_eq ▸ Nat.Coprime.pow_right (d + 1)
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime k hk_cop
  have hu_val : (u : ZMod q) = ((k : ℤ) : ZMod q) := by simp [u]
  have hk_mul_D : ((k : ℤ) : ZMod q) * (D : ZMod q) = (D : ZMod q) := by
    have hkq : k = 2 * (k / 2) + 1 := by omega
    have hcast : k * D = q * (k / 2) + D := by dsimp only [q]; nlinarith
    calc ((k : ℤ) : ZMod q) * (D : ZMod q) = ((k * D : ℕ) : ZMod q) := by push_cast; rfl
      _ = (D : ZMod q) := by rw [hcast]; simp
  have h1Dk : (1 + (D : ZMod q)) * (u : ZMod q) = ((ℓ : ℤ) : ZMod q) := by
    rw [hu_val, add_mul, one_mul, mul_comm (D : ZMod q), hk_mul_D, hℓ_eq]
  have hm1Dk : (-1 + (D : ZMod q)) * (u : ZMod q) = -((ℓ : ℤ) : ZMod q) := by
    rw [hu_val, add_mul, neg_one_mul, mul_comm (D : ZMod q), hk_mul_D, hℓ_eq, neg_add, hD_neg]
  let R₀ : Finset (ZMod q) := Finset.univ.filter fun w : ZMod q ↦
    w.val < D ∧ (w.val % 4 = 0 ∨ w.val % 4 = 1)
  let R : Finset (ZMod q) := R₀.image (· * (u : ZMod q))
  have h0R₀ : (0 : ZMod q) ∈ R₀ := by simp [R₀, show 0 < D by omega]
  have h2R₀ : ((2 : ℕ) : ZMod q) ∉ R₀ := by
    simp only [R₀, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _; rw [ZMod.val_natCast_of_lt (by omega)]; decide
  have hinj : Function.Injective (· * (u : ZMod q)) := fun a b hab ↦ by
    simpa [mul_assoc, ← Units.val_mul] using
      congrArg (fun z : ZMod q ↦ z * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) hab
  have hR_nu : (R : Set (ZMod q)) ≠ Set.univ := ne_univ_of_notMem' ((2 : ℕ) * (u : ZMod q)) <| by
    intro hmem; obtain ⟨w, hwR₀, hw⟩ := Finset.mem_image.mp hmem; exact h2R₀ ((hinj hw) ▸ hwR₀)
  refine ⟨_, isProperRegularSet_cosetUnion hq_dvd hreg R
    ⟨0 * (u : ZMod q), Finset.mem_image_of_mem _ h0R₀⟩ hR_nu fun r ↦ ?_⟩
  have hmem_iff (w : ZMod q) : w * (u : ZMod q) ∈ R ↔ w ∈ R₀ := by
    simp only [R, Finset.mem_image]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ hinj hae ▸ ha, fun hw ↦ ⟨w, hw, rfl⟩⟩
  let r₀ : ZMod q := r * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)
  have hr_eq : r = r₀ * (u : ZMod q) := by simp [r₀, mul_assoc, ← Units.val_mul]
  have hadd_u (a b : ZMod q) (hb : b = a * (u : ZMod q)) : r + b ∈ R ↔ r₀ + a ∈ R₀ := by
    rw [hr_eq, hb, ← add_mul, hmem_iff]
  rw [countP_map_add_four_eq, ite_self]
  simp only [hadd_u 1 _ (by rw [hu_val, one_mul]), hadd_u (-1) _ (by rw [hu_val, neg_one_mul]),
    hadd_u _ _ h1Dk.symm, hadd_u _ _ hm1Dk.symm, R₀, Finset.mem_filter, Finset.mem_univ, true_and]
  exact zmod_two_pow_add_val_lt hD8 hD4 r₀

/-- **Case 9(i) of `\label{thm:main}`**: for `k % 8 = 1` and `ℓ % 8 ∈ {1, 3}`, a `4`-regular
circulant quartic graph `circulantQuarticGraph n k ℓ` admits a `(1, 1)`-regular set if and only
if `n = 8 * m` (`0 < m`) and either `ℓ % 8 = 3`, or `ℓ % 8 = 1` and
`Nat.gcd (8 * m) |k - ℓ| = Nat.gcd (4 * m) |k - ℓ|`. -/
theorem hasRegularSet_one_one_iff_of_mod_eight {n k ℓ : ℕ} [NeZero n]
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 8 = 1) (hℓ : ℓ % 8 = 1 ∨ ℓ % 8 = 3) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 1 1 ↔
      ∃ m : ℕ, 0 < m ∧ n = 8 * m ∧
        (ℓ % 8 = 3 ∨
          (ℓ % 8 = 1 ∧
            Nat.gcd (8 * m) (Int.natAbs ((k : ℤ) - ℓ)) =
              Nat.gcd (4 * m) (Int.natAbs ((k : ℤ) - ℓ)))) := by
  constructor
  · intro hhas
    obtain ⟨m, hm_eq⟩ : 8 ∣ n := by
      simpa [Fintype.card_multiplicative, ZMod.card] using
        eight_dvd_of_hasProperRegularSet_one_one hreg hhas
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (by omega)
    refine ⟨m, hm_pos, hm_eq, ?_⟩
    rcases hℓ with hℓ1 | hℓ3
    · refine Or.inr ⟨hℓ1, gcd_eight_eq_four_of_not_two_pow_dvd hm_pos fun h ↦ ?_⟩
      exact (hm_eq ▸ not_two_pow_dvd_diff_of_one_one hreg hk hℓ1 hhas) (Int.natCast_dvd.mpr h)
    · exact Or.inl hℓ3
  · rintro ⟨m, _, rfl, hℓ3 | ⟨hℓ1, hgcd⟩⟩
    · exact ⟨_, isRegularSet_one_one_of_mod_eight_three (dvd_mul_right 8 m) hreg
        (by omega) (by omega)⟩
    · exact isRegularSet_one_one_of_gcd_eq hreg hk hℓ1 rfl hgcd

/-- **Complement of Case 9(i) (`(3, 3)`-regular sets)**: for `k % 8 = 1` and `ℓ % 8 ∈ {1, 3}`,
a `4`-regular circulant quartic graph `circulantQuarticGraph n k ℓ` admits a `(3, 3)`-regular set
if and only if `n = 8 * m` (`0 < m`) and either `ℓ % 8 = 3`, or `ℓ % 8 = 1` and
`Nat.gcd (8 * m) |k - ℓ| = Nat.gcd (4 * m) |k - ℓ|`. -/
theorem hasRegularSet_three_three_iff_of_mod_eight {n k ℓ : ℕ} [NeZero n]
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4)
    (hk : k % 8 = 1) (hℓ : ℓ % 8 = 1 ∨ ℓ % 8 = 3) :
    (circulantQuarticGraph n k ℓ).HasProperRegularSet 3 3 ↔
      ∃ m : ℕ, 0 < m ∧ n = 8 * m ∧
        (ℓ % 8 = 3 ∨
          (ℓ % 8 = 1 ∧
            Nat.gcd (8 * m) (Int.natAbs ((k : ℤ) - ℓ)) =
              Nat.gcd (4 * m) (Int.natAbs ((k : ℤ) - ℓ)))) := by
  rw [← hasRegularSet_nat_iff_compl hreg (by decide : 1 ≤ 4) (by decide : 1 ≤ 4)]
  exact hasRegularSet_one_one_iff_of_mod_eight hreg hk hℓ

end CaseNineOne

end Papers.arxiv_2609_09414
