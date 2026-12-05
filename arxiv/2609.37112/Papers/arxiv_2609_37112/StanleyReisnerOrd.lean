module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Huo, Guangjun Zhu, Jiaxin Li, "The
   $\mathrm{v}$-number of powers of ideals associated with chessboard complexes",
   arXiv:2609.37112 (v1), https://arxiv.org/abs/2609.37112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37112.ChessboardComplex

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# v-Number of Ordinary Powers of Chessboard Stanley–Reisner Ideals

This module establishes exact formulas for the `v`-number `MvPolynomial.vNumber` of ordinary
powers `chessboardSRIdeal k m n ^ t` of the Stanley–Reisner ideal of the chessboard complex
`chessboardComplex m n` over any field `k` under standard Lean axioms.

## Main declarations

- `vNumber_chessboardSRIdeal_one_one_pow`, `vNumber_chessboardSRIdeal_one_pow`: boundary formulas
  for `m = n = 1` and `m = 1`, `2 ≤ n`, valid for all `1 ≤ t`.
- `vNumber_chessboardSRIdeal`: the first-power formula
  `vNumber (chessboardSRIdeal k m n) = if m = n then m - 1 else m` for `1 ≤ m ≤ n`.
- `lowbound1_chessboardSRIdeal_pow`: the degree lower bound
  `max (2 * t - 1) m ≤ vNumber (chessboardSRIdeal k m n ^ t)` for `2 ≤ m ≤ n` and `2 ≤ t`.
- `vNumber_chessboardSRIdeal_pow_le_half`: `vNumber (chessboardSRIdeal k m n ^ t) = m` for
  `4 ≤ m ≤ n` and `2 ≤ t`, `2 * t ≤ m`.
- `vNumber_chessboardSRIdeal_pow_ge_half`: `vNumber (chessboardSRIdeal k m n ^ t) = 2 * t - 1`
  for `2 ≤ m ≤ n` and `m + 1 ≤ 2 * t`.
- `vNumber_chessboardSRIdeal_pow`: unified formula across all `1 ≤ m ≤ n` and `2 ≤ t`.

## Source correspondence

Formalizes Introduction Theorems 1–2 and the ordinary-powers part of Section 3
(, , , Theorems 3.3 and
3.4) of `arXiv:2609.37112v1` (`vnumberchessboard.tex`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37112

open MvPolynomial

/-! ### 1. Monomial, isolation, and column-pairing helpers -/

section Helpers

private lemma isHomogeneous_monomial_one' {V R : Type*} [CommSemiring R] (s : V →₀ ℕ) :
    (monomial s (1 : R)).IsHomogeneous (s.sum fun _ e ↦ e) :=
  isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum])
private lemma sum_monomial_add_eq {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ e ↦ e) = a.sum (fun _ e ↦ e) + b.sum (fun _ e ↦ e) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
private lemma sum_monomial_nsmul_eq {V : Type*} (c : ℕ) (a : V →₀ ℕ) :
    (c • a).sum (fun _ e ↦ e) = c * a.sum (fun _ e ↦ e) := by
  rw [← coordVarDeg_univ, coordVarDeg_smul, coordVarDeg_univ]
private lemma monomial_nsmul_one {V R : Type*} [CommSemiring R] (α : V →₀ ℕ) (k : ℕ) :
    monomial (k • α) (1 : R) = monomial α (1 : R) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, add_comm (k • α), pow_succ', ← ih, monomial_mul_monomial, one_mul]
private lemma card_support_le_sum {V : Type*} (s : V →₀ ℕ) :
    s.support.card ≤ s.sum (fun _ e ↦ e) := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun x hx ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)

private lemma monomial_notMem_of_sum_lt_alphaDeg {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} {s : V →₀ ℕ} (hlt : s.sum (fun _ e ↦ e) < alphaDeg I) :
    monomial s (1 : k) ∉ I := by
  intro hmem
  have hne : monomial s (1 : k) ≠ 0 := fun hz ↦ by
    have hc := congrArg (fun p : MvPolynomial V k ↦ p.coeff s) hz
    classical
    rw [coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  have hle : alphaDeg I ≤ s.sum (fun _ e ↦ e) :=
    Nat.sInf_le ⟨monomial s (1 : k), hmem, hne, isHomogeneous_monomial_one' s⟩
  omega

private lemma chessboardSRIdeal_pow_ne_top (R : Type*) [CommSemiring R] [Nontrivial R]
    {m n t : ℕ} (ht : 1 ≤ t) : chessboardSRIdeal R m n ^ t ≠ ⊤ := fun htop ↦ by
  have h1 : (1 : MvPolynomial (Fin m × Fin n) R) ∈ chessboardSRIdeal R m n :=
    Ideal.pow_le_self (by omega) (htop ▸ Submodule.mem_top)
  rw [← squarefreeMonomial_empty R, chessboardSRIdeal_def,
    squarefreeMonomial_mem_stanleyReisnerIdeal_iff, Finset.coe_empty,
    mem_chessboardComplex_iff_pairwise] at h1
  exact h1 (Set.pairwise_empty _)

private lemma colon_monomial_eq_idealOfVars_of_le {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) {s : V →₀ ℕ}
    (hs : monomial s (1 : k) ∉ I)
    (hle : idealOfVars V k ≤ I.colon ({monomial s (1 : k)} : Set (MvPolynomial V k))) :
    I.colon ({monomial s (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k := by
  refine le_antisymm (fun g hg ↦ ?_) hle
  rw [← coordVarIdeal_univ, mem_coordVarIdeal_iff]
  intro m hm
  have hm_col : monomial m (1 : k) ∈ I.colon ({monomial s (1 : k)} : Set (MvPolynomial V k)) :=
    (hI.isMonomialIdeal_colon_singleton_monomial s).mem_iff.mp hg m hm
  have hm_ne : m ≠ 0 := fun hm0 ↦ by
    subst hm0
    rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_zero', map_one, one_mul] at hm_col
    exact hs hm_col
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp hm_ne
  exact ⟨v, Set.mem_univ v, by simpa using hv⟩

private lemma exists_monomial_vNumber_witness {V k : Type*} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hne_top : I ≠ ⊤) :
    ∃ P ∈ I.associatedPrimes, ∃ s : V →₀ ℕ,
      s.sum (fun _ e ↦ e) = vNumber I ∧
      I.colon ({monomial s (1 : k)} : Set (MvPolynomial V k)) = P := by
  have : Nontrivial (MvPolynomial V k ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  have : IsNoetherianRing (MvPolynomial V k) := MvPolynomial.isNoetherianRing
  have hass : I.associatedPrimes.Nonempty := by
    rw [Ideal.ideal_associatedPrimes_eq_quotient]
    exact associatedPrimes.nonempty (MvPolynomial V k) (MvPolynomial V k ⧸ I)
  obtain ⟨P₀, hP₀⟩ := hass
  obtain ⟨s₀, _, hs₀_col⟩ := exists_monomial_colon_eq_of_mem_associatedPrimes hI hP₀
  have hS_ne : ({d : ℕ | ∃ P ∈ I.associatedPrimes, ∃ s : V →₀ ℕ,
      s.sum (fun _ e ↦ e) = d ∧
      I.colon ({monomial s (1 : k)} : Set (MvPolynomial V k)) = P}).Nonempty :=
    ⟨_, P₀, hP₀, s₀, rfl, hs₀_col⟩
  have hmem := Nat.sInf_mem hS_ne
  rw [Set.mem_ofPred_eq, ← vNumber_eq_sInf_monomial hI] at hmem
  exact hmem

private lemma exists_collinear_pair_of_mem_chessboardSRIdeal {R : Type*} [CommSemiring R]
    [Nontrivial R] {m n : ℕ} {α : (Fin m × Fin n) →₀ ℕ}
    (hα : α ∈ monomialUpperSet (chessboardSRIdeal R m n)) :
    ∃ a b : Fin m × Fin n,
      a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) ∧ a ∈ α.support ∧ b ∈ α.support := by
  classical
  have hmem : monomial α (1 : R) ∈ chessboardSRIdeal R m n := hα
  rw [chessboardSRIdeal_def, mem_stanleyReisnerIdeal_iff, support_monomial,
    ite_eq_right one_ne_zero] at hmem
  have hnot := hmem α (Finset.mem_singleton_self _)
  rw [mem_chessboardComplex_iff_pairwise] at hnot
  simp only [Set.Pairwise, Finset.mem_coe, ne_eq] at hnot
  push Not at hnot
  obtain ⟨a, ha, b, hb, hne, hrc⟩ := hnot
  refine ⟨a, b, hne, ?_, ha, hb⟩
  by_cases h1 : a.1 = b.1
  · exact Or.inl h1
  · exact Or.inr (hrc h1)

private lemma monomial_mem_chessboardSRIdeal_pow_of_isolated {R : Type*} [CommSemiring R]
    [Nontrivial R] {m n t : ℕ} {U : Set (Fin m × Fin n)} {δ δ' : (Fin m × Fin n) →₀ ℕ}
    (hiso : ∀ x ∈ U, ∀ y ∈ δ.support, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2)
    (hle : ∀ v, v ∉ U → δ v ≤ δ' v)
    (hmem : monomial δ (1 : R) ∈ chessboardSRIdeal R m n ^ t) :
    monomial δ' (1 : R) ∈ chessboardSRIdeal R m n ^ t := by
  classical
  have hI := isMonomialIdeal_chessboardSRIdeal R m n
  obtain ⟨f, hfI, hfle⟩ :=
    hI.mem_monomialUpperSet_pow_iff.mp (mem_monomialUpperSet_iff.mpr hmem)
  have hex : ∀ j : Fin t, ∃ a b : Fin m × Fin n,
      a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) ∧ a ∈ (f j).support ∧ b ∈ (f j).support :=
    fun j ↦ exists_collinear_pair_of_mem_chessboardSRIdeal (hfI j)
  choose a b hne hrc ha hb using hex
  have hsupp_sub (j : Fin t) : (f j).support ⊆ δ.support := by
    intro v hv
    have hv_pos : 0 < (f j) v := Finsupp.mem_support_iff.mp hv |> Nat.pos_of_ne_zero
    have hfj_le : f j ≤ δ :=
      (Finset.single_le_sum (f := f) (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans hfle
    exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_lt_of_le hv_pos (hfj_le v)))
  have ha_notU (j : Fin t) : a j ∉ U := fun haU ↦ by
    have hdisj := hiso (a j) haU (b j) (hsupp_sub j (hb j)) (hne j)
    rcases hrc j with h1 | h2
    · exact hdisj.1 h1
    · exact hdisj.2 h2
  have hb_notU (j : Fin t) : b j ∉ U := fun hbU ↦ by
    have hdisj := hiso (b j) hbU (a j) (hsupp_sub j (ha j)) (hne j).symm
    rcases hrc j with h1 | h2
    · exact hdisj.1 h1.symm
    · exact hdisj.2 h2.symm
  let p : Fin t → (Fin m × Fin n) →₀ ℕ := fun j ↦
    Finsupp.single (a j) 1 + Finsupp.single (b j) 1
  have hpI (j : Fin t) : p j ∈ monomialUpperSet (chessboardSRIdeal R m n) := by
    rw [mem_monomialUpperSet_iff]
    change monomial (Finsupp.single (a j) 1 + Finsupp.single (b j) 1) (1 : R) ∈
      chessboardSRIdeal R m n
    rw [← one_mul (1 : R), ← monomial_mul_monomial, ← X, ← X]
    exact X_mul_X_mem_chessboardSRIdeal R (hne j) (hrc j)
  have hpf (j : Fin t) : p j ≤ f j := by
    intro v
    dsimp only [p]
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hva : a j = v
    · subst hva
      rw [ite_eq_left rfl, ite_eq_right (hne j).symm, add_zero]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (ha j))
    · rw [ite_eq_right hva, zero_add]
      by_cases hvb : b j = v
      · subst hvb
        rw [ite_eq_left rfl]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hb j))
      · rw [ite_eq_right hvb]
        exact Nat.zero_le _
  have hsum_le : ∑ j, p j ≤ δ' := by
    intro v
    by_cases hv : v ∈ U
    · have hp_zero (j : Fin t) : p j v = 0 := by
        dsimp only [p]
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun h ↦ ha_notU j (by rw [← h]; exact hv),
          Finsupp.single_eq_of_ne fun h ↦ hb_notU j (by rw [← h]; exact hv), add_zero]
      have hsum0 : (∑ j, p j) v = 0 := by
        rw [Finset.sum_apply']
        exact Finset.sum_eq_zero fun j _ ↦ hp_zero j
      rw [hsum0]; exact Nat.zero_le _
    · have h1 : (∑ j, p j) v ≤ (∑ j, f j) v := (Finset.sum_le_sum fun j _ ↦ hpf j) v
      exact h1.trans ((hfle v).trans (hle v hv))
  exact hI.mem_monomialUpperSet_pow_iff.mpr ⟨p, hpI, hsum_le⟩

private lemma exists_two_notMem_fin {k : ℕ} {S : Finset (Fin k)} (hS : S.card + 2 ≤ k) :
    ∃ a b : Fin k, a ≠ b ∧ a ∉ S ∧ b ∉ S := by
  have hcard : 2 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  exact ⟨a, b, hab, (Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hb).2⟩

private lemma exists_one_notMem_fin {k : ℕ} {S : Finset (Fin k)} (hS : S.card + 1 ≤ k) :
    ∃ a : Fin k, a ∉ S := by
  have hcard : 1 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
  exact ⟨a, (Finset.mem_sdiff.mp ha).2⟩

private lemma prod_X_eq_monomial {V R ι : Type*} [CommSemiring R] (S : Finset ι) (g : ι → V) :
    (∏ i ∈ S, (X (g i) : MvPolynomial V R)) =
      monomial (∑ i ∈ S, Finsupp.single (g i) 1) (1 : R) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]

private lemma sum_single_one_deg {V ι : Type*} (S : Finset ι) (g : ι → V) :
    (∑ i ∈ S, Finsupp.single (g i) (1 : ℕ)).sum (fun _ e ↦ e) = S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, sum_monomial_add_eq, Finsupp.sum_single_index rfl, ih,
      Finset.card_insert_of_notMem ha, add_comm]

private lemma prod_col_even_mem_chessboardSRIdeal_pow {R : Type*} [CommSemiring R] {m n : ℕ}
    (c : Fin n) {S : Finset (Fin m)} {k : ℕ} (hk : S.card = 2 * k) :
    (∏ i ∈ S, (X (i, c) : MvPolynomial (Fin m × Fin n) R)) ∈ chessboardSRIdeal R m n ^ k := by
  classical
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS; simp
  | succ k ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hSa_card : (S.erase a).card = 2 * k + 1 := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
    have hSab_card : ((S.erase a).erase b).card = 2 * k := by
      rw [Finset.card_erase_of_mem hb]; omega
    have hprod : (∏ i ∈ S, (X (i, c) : MvPolynomial (Fin m × Fin n) R)) =
        (X (a, c) * X (b, c)) *
          ∏ i ∈ (S.erase a).erase b, (X (i, c) : MvPolynomial (Fin m × Fin n) R) := by
      rw [← Finset.mul_prod_erase S _ ha,
        ← Finset.mul_prod_erase (S.erase a) _ (Finset.mem_erase.mpr ⟨hba, hbS⟩), mul_assoc]
    have hpair : (X (a, c) : MvPolynomial (Fin m × Fin n) R) * X (b, c) ∈
        chessboardSRIdeal R m n :=
      X_mul_X_mem_chessboardSRIdeal R (fun h ↦ hba (congrArg Prod.fst h).symm) (Or.inr rfl)
    rw [hprod, pow_succ']
    exact Ideal.mul_mem_mul hpair (ih hSab_card)

end Helpers

/-! ### 2. Boundary formulas for `m = 1` -/

section Boundary

/-- Boundary `v`-number formula for `m = n = 1` and `1 ≤ t`:
`vNumber (chessboardSRIdeal k 1 1 ^ t) = 0`. -/
theorem vNumber_chessboardSRIdeal_one_one_pow {k : Type*} [Field k] {t : ℕ} (ht : 1 ≤ t) :
    vNumber (chessboardSRIdeal k 1 1 ^ t) = 0 := by
  rw [chessboardSRIdeal_one_one_eq_bot, Ideal.bot_pow (by omega), vNumber_bot]

/-- Boundary `v`-number formula for `m = 1`, `2 ≤ n`, and `1 ≤ t`:
`vNumber (chessboardSRIdeal k 1 n ^ t) = 2 * t - 1`. -/
theorem vNumber_chessboardSRIdeal_one_pow {k : Type*} [Field k] {n t : ℕ}
    (hn : 2 ≤ n) (ht : 1 ≤ t) :
    vNumber (chessboardSRIdeal k 1 n ^ t) = 2 * t - 1 := by
  have hI_mon := isMonomialIdeal_chessboardSRIdeal k 1 n
  have hpow_mon := hI_mon.pow t
  have hge : 2 * t - 1 ≤ vNumber (chessboardSRIdeal k 1 n ^ t) := by
    have hα := hpow_mon.alphaDeg_sub_one_le_vNumber
    rwa [alphaDeg_chessboardSRIdeal_pow le_rfl (by omega) hn t] at hα
  have hle : vNumber (chessboardSRIdeal k 1 n ^ t) ≤ 2 * t - 1 := by
    by_cases ht1 : t = 1
    · subst ht1
      rw [pow_one]
      let q : Fin 1 ↪ Fin n := ⟨fun _ ↦ ⟨0, by omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩
      let T : Set (Fin 1 × Fin n) := (rookGraph q : Set (Fin 1 × Fin n))ᶜ
      let P : Ideal (MvPolynomial (Fin 1 × Fin n) k) := coordVarIdeal k T
      have hP : P ∈ (chessboardSRIdeal k 1 n).associatedPrimes :=
        (mem_associatedPrimes_chessboardSRIdeal_iff (by omega : 1 ≤ n)).mpr ⟨q, rfl⟩
      let s : (Fin 1 × Fin n) →₀ ℕ := Finsupp.single (0, ⟨0, by omega⟩) 1
      have hcol : (chessboardSRIdeal k 1 n).colon
          ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin n) k)) = P := by
        have hsqf := isSquarefreeMonomialIdeal_chessboardSRIdeal k 1 n
        have hcrit := hsqf.colon_minimalSymbolicPow_monomial_eq_coordVarIdeal_iff (t := 1) (m := s)
          le_rfl (chessboardSRIdeal_ne_bot k le_rfl (by omega) hn) hP rfl
        rw [Ideal.minimalSymbolicPow_one_eq_radical,
          (isSquarefreeMonomialIdeal_chessboardSRIdeal k 1 n).isRadical.radical] at hcrit
        refine hcrit.mpr ⟨?_, fun Q hQ hQP ↦ ?_⟩
        · rw [coordVarDeg_eq_zero_iff]
          intro v hv
          by_contra hs0
          have hv_eq : v = (0, ⟨0, by omega⟩) := by
            by_contra hne
            exact hs0 (Finsupp.single_eq_of_ne hne)
          subst hv_eq
          exact hv (Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl))
        · obtain ⟨q', rfl⟩ :=
            (mem_associatedPrimes_chessboardSRIdeal_iff (by omega : 1 ≤ n)).mp hQ
          refine ⟨(rookGraph q' : Set (Fin 1 × Fin n))ᶜ, rfl, (one_le_coordVarDeg_iff _ _).mpr ?_⟩
          refine ⟨(0, ⟨0, by omega⟩), fun hmem ↦ ?_, by simp [s]⟩
          have hq0 : q' 0 = ⟨0, by omega⟩ := mem_rookGraph_iff.mp (Finset.mem_coe.mp hmem)
          have hqq' : q' = q := DFunLike.ext _ _ fun i ↦ by rw [Fin.eq_zero i, hq0]; rfl
          exact hQP (by rw [hqq'])
      have hs_hom : (monomial s (1 : k)).IsHomogeneous (2 * 1 - 1) := by
        simpa [s] using isHomogeneous_monomial_one' (R := k) s
      exact vNumber_le_of_isHomogeneous_colon_eq hP hs_hom hcol
    · have ht2 : 2 ≤ t := by omega
      by_cases hn2 : n = 2
      · subst hn2
        let j0 : Fin 2 := 0
        let j1 : Fin 2 := 1
        let s : (Fin 1 × Fin 2) →₀ ℕ :=
          Finsupp.single (0, j0) (t - 1) + Finsupp.single (0, j1) t
        let T : Set (Fin 1 × Fin 2) := {(0, j0)}
        let P : Ideal (MvPolynomial (Fin 1 × Fin 2) k) := coordVarIdeal k T
        have hcol : (chessboardSRIdeal k 1 2 ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin 2) k)) = P := by
          refine le_antisymm (fun g hg ↦ ?_) ?_
          · rw [mem_coordVarIdeal_iff]
            intro r hr
            have hr_col : monomial r (1 : k) ∈ (chessboardSRIdeal k 1 2 ^ t).colon
                ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin 2) k)) :=
              (hpow_mon.isMonomialIdeal_colon_singleton_monomial s).mem_iff.mp hg r hr
            rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr_col
            rw [monomial_mul_monomial, one_mul] at hr_col
            refine ⟨(0, j0), Set.mem_singleton _, fun hr0 ↦ ?_⟩
            obtain ⟨f, hfI, hfle⟩ :=
              hI_mon.mem_monomialUpperSet_pow_iff.mp (mem_monomialUpperSet_iff.mpr hr_col)
            have hf0 (j : Fin t) : 1 ≤ f j (0, j0) := by
              obtain ⟨a, b, hne, _, ha, hb⟩ :=
                exists_collinear_pair_of_mem_chessboardSRIdeal (hfI j)
              have hfin (x : Fin 1 × Fin 2) : x = (0, j0) ∨ x = (0, j1) := by
                rcases x with ⟨i, c⟩
                rw [Fin.eq_zero i]
                fin_cases c <;> simp [j0, j1]
              rcases hfin a with rfl | rfl
              · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
              · rcases hfin b with rfl | rfl
                · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)
                · exact absurd rfl hne
            have hsum_ge : t ≤ (∑ j : Fin t, f j) (0, j0) := by
              rw [Finset.sum_apply']
              calc t = ∑ _j : Fin t, 1 := by simp
                _ ≤ ∑ j : Fin t, f j (0, j0) := Finset.sum_le_sum fun j _ ↦ hf0 j
            have hle_rs : (∑ j : Fin t, f j) (0, j0) ≤ (r + s) (0, j0) := hfle (0, j0)
            have hs_val : (r + s) (0, j0) = t - 1 := by simp [s, j0, j1, hr0]
            omega
          · dsimp only [P]
            rw [coordVarIdeal_def, Ideal.span_le]
            rintro _ ⟨x, hx, rfl⟩
            rcases Set.mem_singleton_iff.mp hx with rfl
            rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X,
              monomial_mul_monomial, one_mul]
            have hexp : Finsupp.single ((0 : Fin 1), j0) 1 + s =
                t • (Finsupp.single (0, j0) 1 + Finsupp.single (0, j1) 1) := by
              ext v
              rcases v with ⟨i, c⟩
              rw [Fin.eq_zero i]
              fin_cases c <;> simp [s, j0, j1]
              omega
            have hpow : monomial (t • (Finsupp.single ((0 : Fin 1), j0) 1 +
                Finsupp.single (0, j1) 1)) (1 : k) =
                ((X ((0 : Fin 1), j0) : MvPolynomial (Fin 1 × Fin 2) k) * X (0, j1)) ^ t := by
              rw [monomial_nsmul_one, ← one_mul (1 : k), ← monomial_mul_monomial, ← X, ← X]
            rw [hexp, hpow]
            exact Ideal.pow_mem_pow
              (X_mul_X_mem_chessboardSRIdeal k (by decide : ((0 : Fin 1), j0) ≠ (0, j1))
                (Or.inl rfl)) t
        have hP : P ∈ (chessboardSRIdeal k 1 2 ^ t).associatedPrimes :=
          (hpow_mon.mem_associatedPrimes_iff_exists_monomial_colon T).mpr ⟨s, hcol⟩
        have hs_deg : s.sum (fun _ e ↦ e) = 2 * t - 1 := by
          rw [sum_monomial_add_eq, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
          omega
        exact vNumber_le_of_isHomogeneous_colon_eq hP
          (hs_deg ▸ isHomogeneous_monomial_one' (R := k) s) hcol
      · have hn3 : 3 ≤ n := by omega
        let j0 : Fin n := ⟨0, by omega⟩
        let j1 : Fin n := ⟨1, by omega⟩
        let j2 : Fin n := ⟨2, by omega⟩
        let s : (Fin 1 × Fin n) →₀ ℕ :=
          Finsupp.single (0, j0) (t - 1) + Finsupp.single (0, j1) (t - 1) +
            Finsupp.single (0, j2) 1
        have hs_deg : s.sum (fun _ e ↦ e) = 2 * t - 1 := by
          rw [sum_monomial_add_eq, sum_monomial_add_eq, Finsupp.sum_single_index rfl,
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
          omega
        have hs_not : monomial s (1 : k) ∉ chessboardSRIdeal k 1 n ^ t :=
          monomial_notMem_of_sum_lt_alphaDeg
            (by rw [hs_deg, alphaDeg_chessboardSRIdeal_pow le_rfl (by omega) hn t]; omega)
        have hle_ideal : idealOfVars (Fin 1 × Fin n) k ≤
            (chessboardSRIdeal k 1 n ^ t).colon
              ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin n) k)) := by
          rw [Ideal.span_le]
          rintro _ ⟨⟨i, j⟩, rfl⟩
          rw [Fin.eq_zero i, SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
          have hmon_eq : monomial s (1 : k) =
              (X (0, j0) : MvPolynomial (Fin 1 × Fin n) k) ^ (t - 1) *
                X (0, j1) ^ (t - 1) * X (0, j2) := by
            dsimp only [s]
            rw [X_pow_eq_monomial, X_pow_eq_monomial, X, monomial_mul_monomial,
              monomial_mul_monomial, one_mul, one_mul]
          rw [hmon_eq]
          by_cases hj2 : j = j2
          · subst hj2
            have hrewrite : (X ((0 : Fin 1), j2) : MvPolynomial (Fin 1 × Fin n) k) *
                (X (0, j0) ^ (t - 1) * X (0, j1) ^ (t - 1) * X (0, j2)) =
                ((X (0, j0) * X (0, j1)) ^ (t - 2) * (X (0, j0) * X (0, j2))) *
                  (X (0, j1) * X (0, j2)) := by
              have hexp : t - 1 = (t - 2) + 1 := by omega
              rw [hexp, pow_add, pow_one, mul_pow]
              ring
            rw [hrewrite, show t = (t - 2) + 1 + 1 by omega, pow_add, pow_add, pow_one]
            refine Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow ?_ _) ?_) ?_
            · exact X_mul_X_mem_chessboardSRIdeal k (by simp [j0, j1, Fin.ext_iff]) (Or.inl rfl)
            · exact X_mul_X_mem_chessboardSRIdeal k (by simp [j0, j2, Fin.ext_iff]) (Or.inl rfl)
            · exact X_mul_X_mem_chessboardSRIdeal k (by simp [j1, j2, Fin.ext_iff]) (Or.inl rfl)
          · have hrewrite : (X ((0 : Fin 1), j) : MvPolynomial (Fin 1 × Fin n) k) *
                (X (0, j0) ^ (t - 1) * X (0, j1) ^ (t - 1) * X (0, j2)) =
                (X (0, j0) * X (0, j1)) ^ (t - 1) * (X (0, j2) * X (0, j)) := by
              rw [mul_pow]; ring
            rw [hrewrite, show t = (t - 1) + 1 by omega, pow_add, pow_one]
            refine Ideal.mul_mem_mul (Ideal.pow_mem_pow ?_ _) ?_
            · exact X_mul_X_mem_chessboardSRIdeal k (by simp [j0, j1, Fin.ext_iff]) (Or.inl rfl)
            · exact X_mul_X_mem_chessboardSRIdeal k (fun h ↦ hj2 (congrArg Prod.snd h).symm)
                (Or.inl rfl)
        have hcol : (chessboardSRIdeal k 1 n ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin n) k)) =
            coordVarIdeal k Set.univ := by
          rw [coordVarIdeal_univ]
          exact colon_monomial_eq_idealOfVars_of_le hpow_mon hs_not hle_ideal
        have hP : coordVarIdeal k (Set.univ : Set (Fin 1 × Fin n)) ∈
            (chessboardSRIdeal k 1 n ^ t).associatedPrimes :=
          (hpow_mon.mem_associatedPrimes_iff_exists_monomial_colon Set.univ).mpr ⟨s, hcol⟩
        exact vNumber_le_of_isHomogeneous_colon_eq hP
          (hs_deg ▸ isHomogeneous_monomial_one' (R := k) s) hcol
  exact le_antisymm hle hge

end Boundary

/-! ### 3. First power formula -/

section FirstPower

/-- Exact `v`-number formula for the first power `chessboardSRIdeal k m n` with `1 ≤ m ≤ n`:
`vNumber (chessboardSRIdeal k m n) = if m = n then m - 1 else m`. -/
theorem vNumber_chessboardSRIdeal {k : Type*} [Field k] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    vNumber (chessboardSRIdeal k m n) = if m = n then m - 1 else m := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    by_cases hn1 : n = 1
    · subst hn1
      simpa using vNumber_chessboardSRIdeal_one_one_pow (k := k) le_rfl
    · have hn2 : 2 ≤ n := by omega
      simpa [show (1 : ℕ) ≠ n by omega] using
        vNumber_chessboardSRIdeal_one_pow (k := k) hn2 le_rfl
  · have hm2 : 2 ≤ m := by omega
    let d : ℕ := if m = n then m - 1 else m
    have hd_le : d ≤ m := by dsimp [d]; split_ifs <;> omega
    have hle : vNumber (chessboardSRIdeal k m n) ≤ d := by
      let q0 : Fin m ↪ Fin n := rookEmbedding hmn
      let T0 : Set (Fin m × Fin n) := (rookGraph q0 : Set (Fin m × Fin n))ᶜ
      let P0 : Ideal (MvPolynomial (Fin m × Fin n) k) := coordVarIdeal k T0
      have hP0 : P0 ∈ (chessboardSRIdeal k m n).associatedPrimes :=
        (mem_associatedPrimes_chessboardSRIdeal_iff hmn).mpr ⟨q0, rfl⟩
      let F0 : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < d
      let s : (Fin m × Fin n) →₀ ℕ := ∑ i ∈ F0, Finsupp.single (i, q0 i) 1
      have hF0_eq : F0 = Finset.univ.image fun j : Fin d ↦ (⟨j.1, by omega⟩ : Fin m) := by
        ext i
        simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      have hF0_card : F0.card = d := by
        have hinj : Function.Injective (fun j : Fin d ↦ (⟨j.1, by omega⟩ : Fin m)) :=
          fun j1 j2 h ↦ Fin.ext (by simpa using h)
        rw [hF0_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hs_deg : s.sum (fun _ e ↦ e) = d := by
        rw [sum_single_one_deg, hF0_card]
      have hsqf := isSquarefreeMonomialIdeal_chessboardSRIdeal k m n
      have hcol : (chessboardSRIdeal k m n).colon
          ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P0 := by
        have hcrit := hsqf.colon_minimalSymbolicPow_monomial_eq_coordVarIdeal_iff (t := 1) (m := s)
          le_rfl (chessboardSRIdeal_ne_bot k hm hmn (by omega)) hP0 rfl
        rw [Ideal.minimalSymbolicPow_one_eq_radical, hsqf.isRadical.radical] at hcrit
        refine hcrit.mpr ⟨?_, fun Q hQ hQP ↦ ?_⟩
        · rw [coordVarDeg_eq_zero_iff]
          intro v hv
          dsimp only [s]
          rw [Finset.sum_apply']
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          refine Finsupp.single_eq_of_ne fun heq ↦ hv ?_
          rw [heq]
          exact Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl)
        · obtain ⟨q, rfl⟩ := (mem_associatedPrimes_chessboardSRIdeal_iff hmn).mp hQ
          refine ⟨(rookGraph q : Set (Fin m × Fin n))ᶜ, rfl, (one_le_coordVarDeg_iff _ _).mpr ?_⟩
          have hqq0 : q ≠ q0 := fun heq ↦ hQP (by rw [heq])
          have hex : ∃ i ∈ F0, q i ≠ q0 i := by
            by_contra! hall
            apply hqq0
            refine DFunLike.ext _ _ fun i ↦ ?_
            by_cases hi : i ∈ F0
            · exact hall i hi
            · have heq_mn : m = n := by
                by_contra hne
                refine hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                dsimp [d]
                rw [ite_eq_right hne]
                exact i.2
              have hi_val : i.1 = m - 1 := by
                have hlt : ¬ i.1 < m - 1 := by
                  intro hlt
                  refine hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                  dsimp [d]
                  rw [ite_eq_left heq_mn]
                  exact hlt
                omega
              let q_fin : Fin m → Fin m := fun j ↦ ⟨(q j).1, by omega⟩
              have hbij : Function.Bijective q_fin :=
                (Fintype.bijective_iff_injective_and_card q_fin).mpr
                  ⟨fun j1 j2 heq ↦ q.injective (Fin.ext (by simpa [q_fin] using heq)), rfl⟩
              obtain ⟨j, hj⟩ := hbij.2 ⟨(q0 i).1, by omega⟩
              have hqj : q j = q0 i := Fin.ext (by simpa [q_fin] using hj)
              by_cases hji : j = i
              · exact hji ▸ hqj
              · have hjF0 : j ∈ F0 := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hjne : j.1 ≠ i.1 := fun hval ↦ hji (Fin.ext hval)
                  dsimp [d]
                  rw [ite_eq_left heq_mn]
                  omega
                have hq0_eq : q0 j = q0 i := (hall j hjF0).symm.trans hqj
                exact absurd (q0.injective hq0_eq) hji
          obtain ⟨i, hiF0, hqi⟩ := hex
          refine ⟨(i, q0 i), fun hmem ↦ hqi (mem_rookGraph_iff.mp (Finset.mem_coe.mp hmem)), ?_⟩
          have hs_ge : 1 ≤ s (i, q0 i) := by
            have hle_sum : (Finsupp.single (i, q0 i) 1 : (Fin m × Fin n) →₀ ℕ) ≤ s :=
              Finset.single_le_sum (f := fun j ↦ Finsupp.single (j, q0 j) 1)
                (fun _ _ ↦ zero_le) hiF0
            simpa using hle_sum (i, q0 i)
          omega
      exact vNumber_le_of_isHomogeneous_colon_eq hP0
        (hs_deg ▸ isHomogeneous_monomial_one' (R := k) s) hcol
    have hge : d ≤ vNumber (chessboardSRIdeal k m n) := by
      by_contra! hlt
      have hI_ne_top : chessboardSRIdeal k m n ≠ ⊤ := by
        simpa [pow_one] using chessboardSRIdeal_pow_ne_top k (m := m) (n := n) (t := 1) le_rfl
      obtain ⟨P, hP, s, hs_deg, hs_col⟩ :=
        exists_monomial_vNumber_witness (isMonomialIdeal_chessboardSRIdeal k m n) hI_ne_top
      have hcard_lt : s.support.card < d := (card_support_le_sum s).trans_lt (hs_deg ▸ hlt)
      let R_used : Finset (Fin m) := s.support.image Prod.fst
      let C_used : Finset (Fin n) := s.support.image Prod.snd
      have hR_le : R_used.card ≤ s.support.card := Finset.card_image_le
      have hC_le : C_used.card ≤ s.support.card := Finset.card_image_le
      have hex_pair : ∃ c1 c2 : Fin m × Fin n, c1 ≠ c2 ∧ (c1.1 = c2.1 ∨ c1.2 = c2.2) ∧
          (∀ y ∈ s.support, y.1 ≠ c1.1 ∧ y.2 ≠ c1.2) ∧
          (∀ y ∈ s.support, y.1 ≠ c2.1 ∧ y.2 ≠ c2.2) := by
        by_cases heq_mn : m = n
        · have hd : d = m - 1 := ite_eq_left heq_mn
          have hR2 : R_used.card + 2 ≤ m := by omega
          have hC1 : C_used.card + 1 ≤ n := by omega
          obtain ⟨i1, i2, hi12, hi1, hi2⟩ := exists_two_notMem_fin hR2
          obtain ⟨j, hj⟩ := exists_one_notMem_fin hC1
          refine ⟨(i1, j), (i2, j), fun h ↦ hi12 (congrArg Prod.fst h), Or.inr rfl, ?_, ?_⟩
          · intro y hy
            exact ⟨fun h ↦ hi1 (Finset.mem_image.mpr ⟨y, hy, h⟩),
              fun h ↦ hj (Finset.mem_image.mpr ⟨y, hy, h⟩)⟩
          · intro y hy
            exact ⟨fun h ↦ hi2 (Finset.mem_image.mpr ⟨y, hy, h⟩),
              fun h ↦ hj (Finset.mem_image.mpr ⟨y, hy, h⟩)⟩
        · have hd : d = m := ite_eq_right heq_mn
          have hR1 : R_used.card + 1 ≤ m := by omega
          have hC2 : C_used.card + 2 ≤ n := by omega
          obtain ⟨i, hi⟩ := exists_one_notMem_fin hR1
          obtain ⟨j1, j2, hj12, hj1, hj2⟩ := exists_two_notMem_fin hC2
          refine ⟨(i, j1), (i, j2), fun h ↦ hj12 (congrArg Prod.snd h), Or.inl rfl, ?_, ?_⟩
          · intro y hy
            exact ⟨fun h ↦ hi (Finset.mem_image.mpr ⟨y, hy, h⟩),
              fun h ↦ hj1 (Finset.mem_image.mpr ⟨y, hy, h⟩)⟩
          · intro y hy
            exact ⟨fun h ↦ hi (Finset.mem_image.mpr ⟨y, hy, h⟩),
              fun h ↦ hj2 (Finset.mem_image.mpr ⟨y, hy, h⟩)⟩
      obtain ⟨c1, c2, hne12, hrc12, hc1_disj, hc2_disj⟩ := hex_pair
      have hs_notI : monomial s (1 : k) ∉ chessboardSRIdeal k m n := fun hsI ↦
        hP.1.ne_top (top_unique fun r _ ↦ by
          rw [← hs_col, Submodule.mem_colon_singleton, smul_eq_mul]
          exact (chessboardSRIdeal k m n).mul_mem_left r hsI)
      have hnot_P {c : Fin m × Fin n} (hc : ∀ y ∈ s.support, y.1 ≠ c.1 ∧ y.2 ≠ c.2) :
          X c ∉ P := by
        intro hcP
        rw [← hs_col, Submodule.mem_colon_singleton, smul_eq_mul, X,
          monomial_mul_monomial, one_mul] at hcP
        have hmem_pow : monomial (Finsupp.single c 1 + s) (1 : k) ∈
            chessboardSRIdeal k m n ^ 1 := by rwa [pow_one]
        have hiso : ∀ x ∈ ({c} : Set (Fin m × Fin n)),
            ∀ y ∈ (Finsupp.single c 1 + s).support, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
          intro x hx y hy hxy
          rcases Set.mem_singleton_iff.mp hx with rfl
          have hy_s : y ∈ s.support := by
            rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy1 | hy2
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset hy1)).symm hxy
            · exact hy2
          exact ⟨(hc y hy_s).1.symm, (hc y hy_s).2.symm⟩
        have hle_s : ∀ v, v ∉ ({c} : Set (Fin m × Fin n)) →
            (Finsupp.single c (1 : ℕ) + s) v ≤ s v := by
          intro v hv
          rw [Finsupp.add_apply, Finsupp.single_apply,
            ite_eq_right fun h ↦ hv (Set.mem_singleton_iff.mpr h.symm), zero_add]
        have hs1 := monomial_mem_chessboardSRIdeal_pow_of_isolated hiso hle_s hmem_pow
        rw [pow_one] at hs1
        exact hs_notI hs1
      have hmul_P : (X c1 : MvPolynomial (Fin m × Fin n) k) * X c2 ∈ P := by
        rw [← hs_col, Submodule.mem_colon_singleton, smul_eq_mul]
        exact (chessboardSRIdeal k m n).mul_mem_right _
          (X_mul_X_mem_chessboardSRIdeal k hne12 hrc12)
      rcases hP.1.mul_mem_iff_mem_or_mem.mp hmul_P with h1 | h2
      · exact hnot_P hc1_disj h1
      · exact hnot_P hc2_disj h2
    exact le_antisymm hle hge

end FirstPower

/-! ### 4. Lower bound for ordinary powers (`2 ≤ m ≤ n`, `2 ≤ t`) -/

section LowerBound

/-- General lower bound for ordinary powers of `chessboardSRIdeal k m n` when `2 ≤ m ≤ n` and
`2 ≤ t`: `max (2 * t - 1) m ≤ vNumber (chessboardSRIdeal k m n ^ t)`. -/
theorem lowbound1_chessboardSRIdeal_pow {k : Type*} [Field k] {m n t : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) :
    max (2 * t - 1) m ≤ vNumber (chessboardSRIdeal k m n ^ t) := by
  classical
  have hI_mon := isMonomialIdeal_chessboardSRIdeal k m n
  have hpow_mon := hI_mon.pow t
  have hge_alpha : 2 * t - 1 ≤ vNumber (chessboardSRIdeal k m n ^ t) := by
    have hα := hpow_mon.alphaDeg_sub_one_le_vNumber
    rwa [alphaDeg_chessboardSRIdeal_pow (by omega) hmn (by omega) t] at hα
  have hge_m : m ≤ vNumber (chessboardSRIdeal k m n ^ t) := by
    by_contra! hlt
    obtain ⟨P, hP, s, hs_deg, hs_col⟩ := exists_monomial_vNumber_witness hpow_mon
      (chessboardSRIdeal_pow_ne_top k (m := m) (n := n) (t := t) (by omega))
    have hs_not_pow : monomial s (1 : k) ∉ chessboardSRIdeal k m n ^ t := fun hs_mem ↦
      hP.1.ne_top (top_unique fun r _ ↦ by
        rw [← hs_col, Submodule.mem_colon_singleton, smul_eq_mul]
        exact (chessboardSRIdeal k m n ^ t).mul_mem_left r hs_mem)
    have hex_P : ∃ c0 : Fin m × Fin n, X c0 ∈ P := by
      let a0 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let b0 : Fin m × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
      have hpow_mem : ((X a0 : MvPolynomial (Fin m × Fin n) k) * X b0) ^ t ∈ P := by
        rw [← hs_col, Submodule.mem_colon_singleton, smul_eq_mul]
        refine (chessboardSRIdeal k m n ^ t).mul_mem_right _ (Ideal.pow_mem_pow ?_ t)
        exact X_mul_X_mem_chessboardSRIdeal k
          (fun h ↦ by have := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h; simp [a0, b0] at this)
          (Or.inl rfl)
      have hmul_P : (X a0 : MvPolynomial (Fin m × Fin n) k) * X b0 ∈ P :=
        hP.1.mem_of_pow_mem t hpow_mem
      rcases hP.1.mul_mem_iff_mem_or_mem.mp hmul_P with h1 | h2
      · exact ⟨a0, h1⟩
      · exact ⟨b0, h2⟩
    obtain ⟨c0, hc0P⟩ := hex_P
    have hs_prev : monomial s (1 : k) ∈ chessboardSRIdeal k m n ^ (t - 1) := by
      rw [← hs_col, Submodule.mem_colon_singleton, smul_eq_mul, X,
        monomial_mul_monomial, one_mul] at hc0P
      obtain ⟨f, hfI, hfle⟩ :=
        hI_mon.mem_monomialUpperSet_pow_iff.mp (mem_monomialUpperSet_iff.mpr hc0P)
      have hex_j0 : ∃ j0 : Fin t, 1 ≤ f j0 c0 := by
        by_contra! hall
        have hle_s : ∑ j, f j ≤ s := fun v ↦ by
          by_cases hv : v = c0
          · subst hv
            rw [Finset.sum_apply']
            have h0 : ∑ j : Fin t, f j v = 0 := Finset.sum_eq_zero fun j _ ↦ by
              have := hall j
              omega
            rw [h0]
            exact Nat.zero_le _
          · have h1 := hfle v
            rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (ne_comm.mp hv),
              zero_add] at h1
            exact h1
        exact hs_not_pow (hI_mon.mem_monomialUpperSet_pow_iff.mpr ⟨f, hfI, hle_s⟩)
      obtain ⟨j0, hj0⟩ := hex_j0
      have hcard_erase : (Finset.univ.erase j0).card = t - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
      let e := (Finset.equivFinOfCardEq hcard_erase).symm
      let g : Fin (t - 1) → (Fin m × Fin n) →₀ ℕ := fun i ↦ f (e i).1
      have hgI (i : Fin (t - 1)) : g i ∈ monomialUpperSet (chessboardSRIdeal k m n) :=
        hfI (e i).1
      have hsum_erase (v : Fin m × Fin n) :
          (∑ i : Fin (t - 1), g i) v = ∑ j ∈ Finset.univ.erase j0, f j v := by
        rw [Finset.sum_apply']
        calc ∑ i : Fin (t - 1), f (e i).1 v
            = ∑ j : {j : Fin t // j ∈ Finset.univ.erase j0}, f j.1 v :=
              Equiv.sum_comp e fun j ↦ f j.1 v
          _ = ∑ j ∈ Finset.univ.erase j0, f j v := by
              rw [Finset.sum_coe_sort (Finset.univ.erase j0) fun j ↦ f j v]
      have hgle : ∑ i : Fin (t - 1), g i ≤ s := fun v ↦ by
        rw [hsum_erase v]
        by_cases hv : v = c0
        · subst hv
          have hadd : (∑ j ∈ Finset.univ.erase j0, f j v) + f j0 v = (∑ j : Fin t, f j) v := by
            rw [Finset.sum_apply', add_comm,
              Finset.add_sum_erase Finset.univ (fun j ↦ f j v) (Finset.mem_univ j0)]
          have hle_c0 := hfle v
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle_c0
          omega
        · have hsub : (∑ j ∈ Finset.univ.erase j0, f j v) ≤ (∑ j : Fin t, f j) v := by
            rw [Finset.sum_apply']
            exact Finset.sum_le_sum_of_subset (Finset.erase_subset j0 Finset.univ)
          have hle_v := hfle v
          rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (ne_comm.mp hv),
            zero_add] at hle_v
          exact hsub.trans hle_v
      exact hI_mon.mem_monomialUpperSet_pow_iff.mpr ⟨g, hgI, hgle⟩
    have hs_mem_I : monomial s (1 : k) ∈ chessboardSRIdeal k m n :=
      Ideal.pow_le_self (by omega : t - 1 ≠ 0) hs_prev
    obtain ⟨u, v, huv, hrc_uv, hu_supp, hv_supp⟩ :=
      exists_collinear_pair_of_mem_chessboardSRIdeal hs_mem_I
    have hcard_lt : s.support.card < m := (card_support_le_sum s).trans_lt (hs_deg ▸ hlt)
    let R_used : Finset (Fin m) := s.support.image Prod.fst
    let C_used : Finset (Fin n) := s.support.image Prod.snd
    have hex_pair : ∃ c1 c2 : Fin m × Fin n, c1 ≠ c2 ∧ (c1.1 = c2.1 ∨ c1.2 = c2.2) ∧
        (∀ y ∈ s.support, y.1 ≠ c1.1 ∧ y.2 ≠ c1.2) ∧
        (∀ y ∈ s.support, y.1 ≠ c2.1 ∧ y.2 ≠ c2.2) := by
      rcases hrc_uv with huv1 | huv2
      · have hR_eq : R_used = (s.support.erase u).image Prod.fst := by
          refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.erase_subset _ _))
          intro r hr
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
          by_cases hyu : y = u
          · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv_supp⟩,
              by rw [hyu, huv1]⟩
          · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyu, hy⟩, rfl⟩
        have hR_le : R_used.card ≤ s.support.card - 1 := by
          rw [hR_eq]
          exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hu_supp])
        have hC_le : C_used.card ≤ s.support.card := Finset.card_image_le
        obtain ⟨i1, i2, hi12, hi1, hi2⟩ := exists_two_notMem_fin (by omega : R_used.card + 2 ≤ m)
        obtain ⟨j, hj⟩ := exists_one_notMem_fin (by omega : C_used.card + 1 ≤ n)
        refine ⟨(i1, j), (i2, j), fun h ↦ hi12 (congrArg Prod.fst h), Or.inr rfl, ?_, ?_⟩
        · intro y hy
          exact ⟨fun h ↦ hi1 (Finset.mem_image.mpr ⟨y, hy, h⟩),
            fun h ↦ hj (Finset.mem_image.mpr ⟨y, hy, h⟩)⟩
        · intro y hy
          exact ⟨fun h ↦ hi2 (Finset.mem_image.mpr ⟨y, hy, h⟩),
            fun h ↦ hj (Finset.mem_image.mpr ⟨y, hy, h⟩)⟩
      · have hC_eq : C_used = (s.support.erase u).image Prod.snd := by
          refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.erase_subset _ _))
          intro c hc
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
          by_cases hyu : y = u
          · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv_supp⟩,
              by rw [hyu, huv2]⟩
          · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyu, hy⟩, rfl⟩
        have hC_le : C_used.card ≤ s.support.card - 1 := by
          rw [hC_eq]
          exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hu_supp])
        have hR_le : R_used.card ≤ s.support.card := Finset.card_image_le
        obtain ⟨i, hi⟩ := exists_one_notMem_fin (by omega : R_used.card + 1 ≤ m)
        obtain ⟨j1, j2, hj12, hj1, hj2⟩ := exists_two_notMem_fin (by omega : C_used.card + 2 ≤ n)
        refine ⟨(i, j1), (i, j2), fun h ↦ hj12 (congrArg Prod.snd h), Or.inl rfl, ?_, ?_⟩
        · intro y hy
          exact ⟨fun h ↦ hi (Finset.mem_image.mpr ⟨y, hy, h⟩),
            fun h ↦ hj1 (Finset.mem_image.mpr ⟨y, hy, h⟩)⟩
        · intro y hy
          exact ⟨fun h ↦ hi (Finset.mem_image.mpr ⟨y, hy, h⟩),
            fun h ↦ hj2 (Finset.mem_image.mpr ⟨y, hy, h⟩)⟩
    obtain ⟨c1, c2, hne12, hrc12, hc1_disj, hc2_disj⟩ := hex_pair
    have hnot_P {c : Fin m × Fin n} (hc : ∀ y ∈ s.support, y.1 ≠ c.1 ∧ y.2 ≠ c.2) :
        X c ∉ P := by
      intro hcP
      rw [← hs_col, Submodule.mem_colon_singleton, smul_eq_mul, X,
        monomial_mul_monomial, one_mul] at hcP
      have hiso : ∀ x ∈ ({c} : Set (Fin m × Fin n)),
          ∀ y ∈ (Finsupp.single c (1 : ℕ) + s).support, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
        intro x hx y hy hxy
        rcases Set.mem_singleton_iff.mp hx with rfl
        have hy_s : y ∈ s.support := by
          rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy1 | hy2
          · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset hy1)).symm hxy
          · exact hy2
        exact ⟨(hc y hy_s).1.symm, (hc y hy_s).2.symm⟩
      have hle_s : ∀ v, v ∉ ({c} : Set (Fin m × Fin n)) →
          (Finsupp.single c (1 : ℕ) + s) v ≤ s v := by
        intro v hv
        rw [Finsupp.add_apply, Finsupp.single_apply,
          ite_eq_right fun h ↦ hv (Set.mem_singleton_iff.mpr h.symm), zero_add]
      exact hs_not_pow (monomial_mem_chessboardSRIdeal_pow_of_isolated hiso hle_s hcP)
    have hmul_P : ((X c1 : MvPolynomial (Fin m × Fin n) k) * X c2) ^ t ∈ P := by
      rw [← hs_col, Submodule.mem_colon_singleton, smul_eq_mul]
      exact (chessboardSRIdeal k m n ^ t).mul_mem_right _
        (Ideal.pow_mem_pow (X_mul_X_mem_chessboardSRIdeal k hne12 hrc12) t)
    rcases hP.1.mul_mem_iff_mem_or_mem.mp (hP.1.mem_of_pow_mem t hmul_P) with h1 | h2
    · exact hnot_P hc1_disj h1
    · exact hnot_P hc2_disj h2
  exact max_le hge_alpha hge_m

end LowerBound

/-! ### 5. Exact formula for `2 ≤ t ≤ m / 2` (`4 ≤ m ≤ n`) -/

section SmallPowers

/-- Exact `v`-number formula for ordinary powers of `chessboardSRIdeal k m n` in the small-power
regime `4 ≤ m ≤ n` and `2 ≤ t`, `2 * t ≤ m`: `vNumber (chessboardSRIdeal k m n ^ t) = m`. -/
theorem vNumber_chessboardSRIdeal_pow_le_half {k : Type*} [Field k] {m n t : ℕ}
    (hm : 4 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) (htm : 2 * t ≤ m) :
    vNumber (chessboardSRIdeal k m n ^ t) = m := by
  classical
  have hI_mon := isMonomialIdeal_chessboardSRIdeal k m n
  have hpow_mon := hI_mon.pow t
  have hge : m ≤ vNumber (chessboardSRIdeal k m n ^ t) :=
    (le_max_right _ _).trans (lowbound1_chessboardSRIdeal_pow (by omega) hmn ht)
  let F1 : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < 2 * t - 1
  let F2 : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ 2 * t - 1 ≤ j.val
  let j0 : Fin n := ⟨0, by omega⟩
  let colOf (j : Fin m) : Fin n := ⟨j.val + 2 - 2 * t, by omega⟩
  let s1 : (Fin m × Fin n) →₀ ℕ := ∑ i ∈ F1, Finsupp.single (i, j0) 1
  let s2 : (Fin m × Fin n) →₀ ℕ := ∑ j ∈ F2, Finsupp.single (j, colOf j) 1
  let s : (Fin m × Fin n) →₀ ℕ := s1 + s2
  have hF1_eq : F1 = Finset.univ.image fun a : Fin (2 * t - 1) ↦ (⟨a.1, by omega⟩ : Fin m) := by
    ext i
    simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  have hF1_card : F1.card = 2 * t - 1 := by
    have hinj : Function.Injective (fun a : Fin (2 * t - 1) ↦ (⟨a.1, by omega⟩ : Fin m)) :=
      fun a1 a2 h ↦ Fin.ext (by simpa using h)
    rw [hF1_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint F1 F2 := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    omega
  have hunion : F1 ∪ F2 = Finset.univ := by
    ext i
    simp only [F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge i.val (2 * t - 1)
  have hsum_card : F1.card + F2.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hs1_deg : s1.sum (fun _ e ↦ e) = 2 * t - 1 := by
    rw [sum_single_one_deg, hF1_card]
  have hs_deg : s.sum (fun _ e ↦ e) = m := by
    rw [sum_monomial_add_eq, sum_single_one_deg, sum_single_one_deg, hsum_card]
  have hmon_eq : monomial s (1 : k) =
      (∏ i ∈ F1, (X (i, j0) : MvPolynomial (Fin m × Fin n) k)) *
        (∏ j ∈ F2, (X (j, colOf j) : MvPolynomial (Fin m × Fin n) k)) := by
    dsimp only [s, s1, s2]
    rw [prod_X_eq_monomial, prod_X_eq_monomial, monomial_mul_monomial, one_mul]
  let U : Set (Fin m × Fin n) := {x | 2 * t - 1 ≤ x.1.val ∧ x.2 = colOf x.1}
  let T : Set (Fin m × Fin n) := Uᶜ
  let P : Ideal (MvPolynomial (Fin m × Fin n) k) := coordVarIdeal k T
  have hsub : P ≤ (chessboardSRIdeal k m n ^ t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) := by
    dsimp only [P]
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨x, hxT, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, hmon_eq]
    have hxU : x ∉ U := hxT
    by_cases hx1 : x.1 ∈ F1
    · have hx1_lt : x.1.val < 2 * t - 1 := (Finset.mem_filter.mp hx1).2
      by_cases hx2 : x.2 = j0
      · have hcard_er : 1 ≤ (F1.erase x.1).card := by
          rw [Finset.card_erase_of_mem hx1, hF1_card]
          omega
        obtain ⟨r0, hr0⟩ := Finset.card_pos.mp hcard_er
        have hr0x : r0 ≠ x.1 := (Finset.mem_erase.mp hr0).1
        have hr0F1 : r0 ∈ F1 := (Finset.mem_erase.mp hr0).2
        have hF1_er : (F1.erase r0).card = 2 * (t - 1) := by
          rw [Finset.card_erase_of_mem hr0F1, hF1_card]
          omega
        have hprod1 : (∏ i ∈ F1, (X (i, j0) : MvPolynomial (Fin m × Fin n) k)) =
            X (r0, j0) * ∏ i ∈ F1.erase r0, X (i, j0) :=
          (Finset.mul_prod_erase F1 (fun i ↦ (X (i, j0) : MvPolynomial (Fin m × Fin n) k))
            hr0F1).symm
        have hx_eq : (X x : MvPolynomial (Fin m × Fin n) k) = X (x.1, j0) := by
          rw [← hx2]
        rw [hx_eq, hprod1]
        have hrew : (X (x.1, j0) : MvPolynomial (Fin m × Fin n) k) *
            ((X (r0, j0) * ∏ i ∈ F1.erase r0, X (i, j0)) * ∏ j ∈ F2, X (j, colOf j)) =
            ((X (x.1, j0) * X (r0, j0)) * ∏ i ∈ F1.erase r0, X (i, j0)) *
              ∏ j ∈ F2, X (j, colOf j) := by ring
        rw [hrew, show t = 1 + (t - 1) by omega, pow_add, pow_one]
        refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_
          (prod_col_even_mem_chessboardSRIdeal_pow j0 hF1_er))
        exact X_mul_X_mem_chessboardSRIdeal k (fun h ↦ hr0x (congrArg Prod.fst h).symm) (Or.inr rfl)
      · have hF1_er : (F1.erase x.1).card = 2 * (t - 1) := by
          rw [Finset.card_erase_of_mem hx1, hF1_card]
          omega
        have hprod1 : (∏ i ∈ F1, (X (i, j0) : MvPolynomial (Fin m × Fin n) k)) =
            X (x.1, j0) * ∏ i ∈ F1.erase x.1, X (i, j0) :=
          (Finset.mul_prod_erase F1 (fun i ↦ (X (i, j0) : MvPolynomial (Fin m × Fin n) k))
            hx1).symm
        rw [hprod1]
        have hrew : (X x : MvPolynomial (Fin m × Fin n) k) *
            ((X (x.1, j0) * ∏ i ∈ F1.erase x.1, X (i, j0)) * ∏ j ∈ F2, X (j, colOf j)) =
            ((X x * X (x.1, j0)) * ∏ i ∈ F1.erase x.1, X (i, j0)) *
              ∏ j ∈ F2, X (j, colOf j) := by ring
        rw [hrew, show t = 1 + (t - 1) by omega, pow_add, pow_one]
        refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_
          (prod_col_even_mem_chessboardSRIdeal_pow j0 hF1_er))
        exact X_mul_X_mem_chessboardSRIdeal k (fun h ↦ hx2 (congrArg Prod.snd h)) (Or.inl rfl)
    · have hxF2 : x.1 ∈ F2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra! hlt
        exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)⟩
      have hx_ne_col : x.2 ≠ colOf x.1 := fun hcol ↦
        hxU ⟨(Finset.mem_filter.mp hxF2).2, hcol⟩
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by rw [hF1_card]; omega : 0 < F1.card)
      have hF1_er : (F1.erase r0).card = 2 * (t - 1) := by
        rw [Finset.card_erase_of_mem hr0, hF1_card]
        omega
      have hprod1 : (∏ i ∈ F1, (X (i, j0) : MvPolynomial (Fin m × Fin n) k)) =
          X (r0, j0) * ∏ i ∈ F1.erase r0, X (i, j0) :=
        (Finset.mul_prod_erase F1 (fun i ↦ (X (i, j0) : MvPolynomial (Fin m × Fin n) k)) hr0).symm
      have hprod2 : (∏ j ∈ F2, (X (j, colOf j) : MvPolynomial (Fin m × Fin n) k)) =
          X (x.1, colOf x.1) * ∏ j ∈ F2.erase x.1, X (j, colOf j) :=
        (Finset.mul_prod_erase F2 (fun j ↦ (X (j, colOf j) : MvPolynomial (Fin m × Fin n) k))
          hxF2).symm
      rw [hprod1, hprod2]
      have hrew : (X x : MvPolynomial (Fin m × Fin n) k) *
          ((X (r0, j0) * ∏ i ∈ F1.erase r0, X (i, j0)) *
            (X (x.1, colOf x.1) * ∏ j ∈ F2.erase x.1, X (j, colOf j))) =
          ((X x * X (x.1, colOf x.1)) * ∏ i ∈ F1.erase r0, X (i, j0)) *
            (X (r0, j0) * ∏ j ∈ F2.erase x.1, X (j, colOf j)) := by ring
      rw [hrew, show t = 1 + (t - 1) by omega, pow_add, pow_one]
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_
        (prod_col_even_mem_chessboardSRIdeal_pow j0 hF1_er))
      exact X_mul_X_mem_chessboardSRIdeal k (fun h ↦ hx_ne_col (congrArg Prod.snd h)) (Or.inl rfl)
  have hsup : (chessboardSRIdeal k m n ^ t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) ≤ P := by
    intro g hg
    rw [mem_coordVarIdeal_iff]
    intro r hr
    have hr_col : monomial r (1 : k) ∈ (chessboardSRIdeal k m n ^ t).colon
        ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) :=
      (hpow_mon.isMonomialIdeal_colon_singleton_monomial s).mem_iff.mp hg r hr
    rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hr_col
    by_contra! hall
    have hr_sub : ∀ y ∈ r.support, y ∈ U := fun y hy ↦ by
      by_contra hyU
      exact Finsupp.mem_support_iff.mp hy (hall y hyU)
    have hs1_supp : ∀ y ∈ s1.support, y.1 ∈ F1 ∧ y.2 = j0 := fun y hy ↦ by
      have hy_nz : s1 y ≠ 0 := Finsupp.mem_support_iff.mp hy
      dsimp only [s1] at hy_nz
      rw [Finset.sum_apply'] at hy_nz
      obtain ⟨i, hiF1, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy_nz
      have hy_eq : y = (i, j0) := by
        by_contra hne
        exact hi_nz (by rw [Finsupp.single_apply, ite_eq_right (ne_comm.mp hne)])
      rw [hy_eq]
      exact ⟨hiF1, rfl⟩
    have hs2_sub : ∀ y ∈ s2.support, y ∈ U := fun y hy ↦ by
      have hy_nz : s2 y ≠ 0 := Finsupp.mem_support_iff.mp hy
      dsimp only [s2] at hy_nz
      rw [Finset.sum_apply'] at hy_nz
      obtain ⟨j, hjF2, hj_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy_nz
      have hy_eq : y = (j, colOf j) := by
        by_contra hne
        exact hj_nz (by rw [Finsupp.single_apply, ite_eq_right (ne_comm.mp hne)])
      rw [hy_eq]
      exact ⟨(Finset.mem_filter.mp hjF2).2, rfl⟩
    have hiso : ∀ x ∈ U, ∀ y ∈ (r + s).support, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
      intro x hxU y hy hxy
      have hy_cases : y ∈ U ∨ y ∈ s1.support := by
        rcases Finset.mem_union.mp (Finsupp.support_add hy) with hyr | hys
        · exact Or.inl (hr_sub y hyr)
        · rcases Finset.mem_union.mp (Finsupp.support_add hys) with hys1 | hys2
          · exact Or.inr hys1
          · exact Or.inl (hs2_sub y hys2)
      rcases hy_cases with hyU | hys1
      · constructor
        · intro h1
          apply hxy
          exact Prod.ext h1 (by rw [hxU.2, hyU.2, h1])
        · intro h2
          apply hxy
          have hval : (colOf x.1).val = (colOf y.1).val := by rw [← hxU.2, ← hyU.2, h2]
          have hx_ge : 2 * t - 1 ≤ x.1.val := hxU.1
          have hy_ge : 2 * t - 1 ≤ y.1.val := hyU.1
          have h1 : x.1 = y.1 := Fin.ext (by dsimp [colOf] at hval; omega)
          exact Prod.ext h1 h2
      · obtain ⟨hyF1, hy_j0⟩ := hs1_supp y hys1
        have hy_lt : y.1.val < 2 * t - 1 := (Finset.mem_filter.mp hyF1).2
        have hx_ge : 2 * t - 1 ≤ x.1.val := hxU.1
        have hx_col : x.2.val = x.1.val + 2 - 2 * t := by rw [hxU.2]
        constructor
        · intro h1; rw [h1] at hx_ge; omega
        · intro h2; rw [h2, hy_j0] at hx_col; dsimp [j0] at hx_col; omega
    have hle_s1 : ∀ v, v ∉ U → (r + s) v ≤ s1 v := by
      intro v hv
      have hrv : r v = 0 := by
        by_contra hrv0
        exact hv (hr_sub v (Finsupp.mem_support_iff.mpr hrv0))
      have hs2v : s2 v = 0 := by
        by_contra hs20
        exact hv (hs2_sub v (Finsupp.mem_support_iff.mpr hs20))
      rw [Finsupp.add_apply, Finsupp.add_apply, hrv, hs2v, zero_add, add_zero]
    have hs1_mem := monomial_mem_chessboardSRIdeal_pow_of_isolated hiso hle_s1 hr_col
    have hs1_not : monomial s1 (1 : k) ∉ chessboardSRIdeal k m n ^ t :=
      monomial_notMem_of_sum_lt_alphaDeg
        (by rw [hs1_deg, alphaDeg_chessboardSRIdeal_pow (by omega) hmn (by omega) t]; omega)
    exact hs1_not hs1_mem
  have hcol : (chessboardSRIdeal k m n ^ t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P :=
    le_antisymm hsup hsub
  have hP : P ∈ (chessboardSRIdeal k m n ^ t).associatedPrimes :=
    (hpow_mon.mem_associatedPrimes_iff_exists_monomial_colon T).mpr ⟨s, hcol⟩
  have hs_hom : (monomial s (1 : k)).IsHomogeneous m := by
    convert isHomogeneous_monomial_one' (R := k) s
    exact hs_deg.symm
  exact le_antisymm (vNumber_le_of_isHomogeneous_colon_eq hP hs_hom hcol) hge

end SmallPowers

/-! ### 6. Exact formula for `t ≥ (m + 1) / 2` (`2 ≤ m ≤ n`) -/

section LargePowers

/-- Exact `v`-number formula for ordinary powers of `chessboardSRIdeal k m n` in the large-power
regime `2 ≤ m ≤ n` and `m + 1 ≤ 2 * t`: `vNumber (chessboardSRIdeal k m n ^ t) = 2 * t - 1`. -/
theorem vNumber_chessboardSRIdeal_pow_ge_half {k : Type*} [Field k] {m n t : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (htm : m + 1 ≤ 2 * t) :
    vNumber (chessboardSRIdeal k m n ^ t) = 2 * t - 1 := by
  classical
  have ht2 : 2 ≤ t := by omega
  have hI_mon := isMonomialIdeal_chessboardSRIdeal k m n
  have hpow_mon := hI_mon.pow t
  have hge : 2 * t - 1 ≤ vNumber (chessboardSRIdeal k m n ^ t) :=
    (le_max_left _ _).trans (lowbound1_chessboardSRIdeal_pow hm hmn ht2)
  have hle : vNumber (chessboardSRIdeal k m n ^ t) ≤ 2 * t - 1 := by
    rcases Nat.even_or_odd' m with ⟨p, rfl | rfl⟩
    · have hp1 : 1 ≤ p := by omega
      by_cases hp1_eq : p = 1
      · subst hp1_eq
        let q0 : Fin (2 * 1) ↪ Fin n := rookEmbedding hmn
        let T : Set (Fin (2 * 1) × Fin n) := (rookGraph q0 : Set (Fin (2 * 1) × Fin n))ᶜ
        let P : Ideal (MvPolynomial (Fin (2 * 1) × Fin n) k) := coordVarIdeal k T
        have hP : P ∈ (chessboardSRIdeal k (2 * 1) n).associatedPrimes :=
          (mem_associatedPrimes_chessboardSRIdeal_iff hmn).mpr ⟨q0, rfl⟩
        let i0 : Fin (2 * 1) := ⟨0, by omega⟩
        let i1 : Fin (2 * 1) := ⟨1, by omega⟩
        let j0 : Fin n := q0 i0
        let j1 : Fin n := q0 i1
        have hj01 : j0 ≠ j1 := fun h ↦ absurd (q0.injective h) (by simp [i0, i1])
        let s : (Fin (2 * 1) × Fin n) →₀ ℕ :=
          Finsupp.single (i1, j1) 1 +
            (t - 1) • (Finsupp.single (i0, j0) 1 + Finsupp.single (i1, j0) 1)
        have hs_deg : s.sum (fun _ e ↦ e) = 2 * t - 1 := by
          rw [sum_monomial_add_eq, sum_monomial_nsmul_eq, sum_monomial_add_eq,
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
            Finsupp.sum_single_index rfl]
          omega
        have hdeg_T : coordVarDeg T s = t - 1 := by
          have hi1j1 : (i1, j1) ∉ T := fun h ↦
            h (Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl))
          have hi0j0 : (i0, j0) ∉ T := fun h ↦
            h (Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl))
          have hi1j0 : (i1, j0) ∈ T := fun h ↦
            hj01 (mem_rookGraph_iff.mp (Finset.mem_coe.mp h)).symm
          dsimp only [s]
          rw [coordVarDeg_add, coordVarDeg_smul, coordVarDeg_add,
            coordVarDeg_single_of_notMem hi1j1, coordVarDeg_single_of_notMem hi0j0,
            coordVarDeg_single_of_mem hi1j0]
          simp
        have hsub : P ≤ (chessboardSRIdeal k (2 * 1) n ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin (2 * 1) × Fin n) k)) := by
          dsimp only [P]
          rw [coordVarIdeal_def, Ideal.span_le]
          rintro _ ⟨x, hxT, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
          have hmon_eq : monomial s (1 : k) =
              (X (i1, j1) : MvPolynomial (Fin (2 * 1) × Fin n) k) *
                (X (i0, j0) * X (i1, j0)) ^ (t - 1) := by
            dsimp only [s]
            rw [X, X, X, monomial_mul_monomial, show (1 : k) * 1 = 1 from mul_one 1,
              ← monomial_nsmul_one, monomial_mul_monomial, show (1 : k) * 1 = 1 from mul_one 1]
          rw [hmon_eq]
          have hi_cases : x.1 = i0 ∨ x.1 = i1 := by
            have hx_lt := x.1.isLt
            by_cases h0 : x.1.val = 0
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext (by dsimp [i1]; omega))
          rcases hi_cases with hx1 | hx1
          · have hx2 : x.2 ≠ j0 := fun h ↦
              hxT (Finset.mem_coe.mpr (mem_rookGraph_iff.mpr (by rw [hx1, h])))
            have hrew : (X x : MvPolynomial (Fin (2 * 1) × Fin n) k) *
                (X (i1, j1) * (X (i0, j0) * X (i1, j0)) ^ (t - 1)) =
                ((X (i0, x.2) * X (i0, j0)) * (X (i1, j0) * X (i1, j1))) *
                  (X (i0, j0) * X (i1, j0)) ^ (t - 2) := by
              have hexp : t - 1 = 1 + (t - 2) := by omega
              rw [show x = (i0, x.2) from Prod.ext hx1 rfl, hexp, pow_add, pow_one]
              ring
            rw [hrew]
            have hmem : ((X (i0, x.2) : MvPolynomial (Fin (2 * 1) × Fin n) k) * X (i0, j0)) *
                (X (i1, j0) * X (i1, j1)) * (X (i0, j0) * X (i1, j0)) ^ (t - 2) ∈
                chessboardSRIdeal k (2 * 1) n ^ (1 + 1 + (t - 2)) := by
              rw [pow_add, pow_add, pow_one]
              refine Ideal.mul_mem_mul (Ideal.mul_mem_mul ?_ ?_) (Ideal.pow_mem_pow ?_ _)
              · exact X_mul_X_mem_chessboardSRIdeal k (fun h ↦ hx2 (congrArg Prod.snd h))
                  (Or.inl rfl)
              · exact X_mul_X_mem_chessboardSRIdeal k (fun h ↦ hj01 (congrArg Prod.snd h))
                  (Or.inl rfl)
              · exact X_mul_X_mem_chessboardSRIdeal k (by simp [i0, i1]) (Or.inr rfl)
            rwa [show 1 + 1 + (t - 2) = t by omega] at hmem
          · have hx2 : x.2 ≠ j1 := fun h ↦
              hxT (Finset.mem_coe.mpr (mem_rookGraph_iff.mpr (by rw [hx1, h])))
            have hrew : (X x : MvPolynomial (Fin (2 * 1) × Fin n) k) *
                (X (i1, j1) * (X (i0, j0) * X (i1, j0)) ^ (t - 1)) =
                (X (i1, x.2) * X (i1, j1)) * (X (i0, j0) * X (i1, j0)) ^ (t - 1) := by
              rw [show x = (i1, x.2) from Prod.ext hx1 rfl]
              ring
            rw [hrew]
            have hmem : ((X (i1, x.2) : MvPolynomial (Fin (2 * 1) × Fin n) k) * X (i1, j1)) *
                (X (i0, j0) * X (i1, j0)) ^ (t - 1) ∈
                chessboardSRIdeal k (2 * 1) n ^ (1 + (t - 1)) := by
              rw [pow_add, pow_one]
              refine Ideal.mul_mem_mul ?_ (Ideal.pow_mem_pow ?_ _)
              · exact X_mul_X_mem_chessboardSRIdeal k (fun h ↦ hx2 (congrArg Prod.snd h))
                  (Or.inl rfl)
              · exact X_mul_X_mem_chessboardSRIdeal k (by simp [i0, i1]) (Or.inr rfl)
            rwa [show 1 + (t - 1) = t by omega] at hmem
        have hsqf := isSquarefreeMonomialIdeal_chessboardSRIdeal k (2 * 1) n
        have hcol : (chessboardSRIdeal k (2 * 1) n ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin (2 * 1) × Fin n) k)) = P :=
          hsqf.colon_monomial_eq_of_le_minimalSymbolicPow (by omega) hpow_mon
            (Ideal.pow_le_minimalSymbolicPow _ t) hP rfl hdeg_T hsub
        have hP_ass : P ∈ (chessboardSRIdeal k (2 * 1) n ^ t).associatedPrimes :=
          (hpow_mon.mem_associatedPrimes_iff_exists_monomial_colon T).mpr ⟨s, hcol⟩
        have hs_hom : (monomial s (1 : k)).IsHomogeneous (2 * t - 1) := by
          rw [← hs_deg]
          exact isHomogeneous_monomial_one' (R := k) s
        exact vNumber_le_of_isHomogeneous_colon_eq hP_ass hs_hom hcol
      · have hp2 : 2 ≤ p := by omega
        have hpt : p + 1 ≤ t := by omega
        let i0 : Fin (2 * p) := ⟨0, by omega⟩
        let i1 : Fin (2 * p) := ⟨1, by omega⟩
        let im1 : Fin (2 * p) := ⟨2 * p - 1, by omega⟩
        let j0 : Fin n := ⟨0, by omega⟩
        let F : Finset (Fin (2 * p)) := Finset.univ.erase im1
        have hF_card : F.card = 2 * p - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        let s : (Fin (2 * p) × Fin n) →₀ ℕ :=
          Finsupp.single (im1, j0) 2 +
            (t - p - 1) • (Finsupp.single (i0, j0) 1 + Finsupp.single (i1, j0) 1) +
            ∑ i ∈ F, Finsupp.single (i, j0) 1
        have hs_deg : s.sum (fun _ e ↦ e) = 2 * t - 1 := by
          rw [sum_monomial_add_eq, sum_monomial_add_eq, sum_monomial_nsmul_eq, sum_monomial_add_eq,
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
            Finsupp.sum_single_index rfl, sum_single_one_deg, hF_card]
          omega
        have hs_not : monomial s (1 : k) ∉ chessboardSRIdeal k (2 * p) n ^ t :=
          monomial_notMem_of_sum_lt_alphaDeg
            (by rw [hs_deg, alphaDeg_chessboardSRIdeal_pow (by omega) hmn (by omega) t]; omega)
        have hmon_eq : monomial s (1 : k) =
            (X (im1, j0) : MvPolynomial (Fin (2 * p) × Fin n) k) ^ 2 *
              (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) * ∏ i ∈ F, X (i, j0) := by
          dsimp only [s]
          rw [← one_mul (1 : k), ← monomial_mul_monomial, ← one_mul (1 : k),
            ← monomial_mul_monomial, ← X_pow_eq_monomial, monomial_nsmul_one, ← one_mul (1 : k),
            ← monomial_mul_monomial, ← X, ← X, prod_X_eq_monomial]
          simp only [mul_one]
        have hpair01 : (X (i0, j0) : MvPolynomial (Fin (2 * p) × Fin n) k) * X (i1, j0) ∈
            chessboardSRIdeal k (2 * p) n :=
          X_mul_X_mem_chessboardSRIdeal k (by simp [i0, i1, Fin.ext_iff]) (Or.inr rfl)
        have huniv_pow : (∏ i : Fin (2 * p), (X (i, j0) : MvPolynomial (Fin (2 * p) × Fin n) k)) ∈
            chessboardSRIdeal k (2 * p) n ^ p :=
          prod_col_even_mem_chessboardSRIdeal_pow j0 (by simp)
        have hF_full : (X (im1, j0) : MvPolynomial (Fin (2 * p) × Fin n) k) *
            ∏ i ∈ F, X (i, j0) = ∏ i : Fin (2 * p), X (i, j0) :=
          Finset.mul_prod_erase Finset.univ (fun i ↦ (X (i, j0) : MvPolynomial _ k))
            (Finset.mem_univ im1)
        have hle_ideal : idealOfVars (Fin (2 * p) × Fin n) k ≤
            (chessboardSRIdeal k (2 * p) n ^ t).colon
              ({monomial s (1 : k)} : Set (MvPolynomial (Fin (2 * p) × Fin n) k)) := by
          rw [Ideal.span_le]
          rintro _ ⟨x, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, hmon_eq]
          by_cases hx2 : x.2 = j0
          · by_cases hx1 : x.1 = im1
            · obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by rw [hF_card]; omega : 0 < F.card)
              have hF1_card : (F.erase r1).card = 2 * p - 2 := by
                rw [Finset.card_erase_of_mem hr1, hF_card]; omega
              obtain ⟨r2, hr2⟩ :=
                Finset.card_pos.mp (by rw [hF1_card]; omega : 0 < (F.erase r1).card)
              have hF2_card : ((F.erase r1).erase r2).card = 2 * p - 3 := by
                rw [Finset.card_erase_of_mem hr2, hF1_card]; omega
              obtain ⟨r3, hr3⟩ :=
                Finset.card_pos.mp (by rw [hF2_card]; omega : 0 < ((F.erase r1).erase r2).card)
              have hF3_card : (((F.erase r1).erase r2).erase r3).card = 2 * (p - 2) := by
                rw [Finset.card_erase_of_mem hr3, hF2_card]; omega
              have hr1_ne : r1 ≠ im1 := (Finset.mem_erase.mp hr1).1
              have hr2_ne : r2 ≠ im1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2).2).1
              have hr3_ne : r3 ≠ im1 :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr3).2).2).1
              have hprod_split : (∏ i ∈ F, (X (i, j0) : MvPolynomial (Fin (2 * p) × Fin n) k)) =
                  X (r1, j0) * X (r2, j0) * X (r3, j0) *
                    ∏ i ∈ ((F.erase r1).erase r2).erase r3, X (i, j0) := by
                rw [← Finset.mul_prod_erase F _ hr1,
                  ← Finset.mul_prod_erase (F.erase r1) _ hr2,
                  ← Finset.mul_prod_erase ((F.erase r1).erase r2) _ hr3]
                ring
              have hrew : (X x : MvPolynomial (Fin (2 * p) × Fin n) k) *
                  (X (im1, j0) ^ 2 * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                    ∏ i ∈ F, X (i, j0)) =
                  (X (im1, j0) * X (r1, j0)) * (X (im1, j0) * X (r2, j0)) *
                    (X (im1, j0) * X (r3, j0)) * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                    ∏ i ∈ ((F.erase r1).erase r2).erase r3, X (i, j0) := by
                rw [show x = (im1, j0) from Prod.ext hx1 hx2, hprod_split]
                ring
              rw [hrew]
              have hmem : (X (im1, j0) : MvPolynomial (Fin (2 * p) × Fin n) k) * X (r1, j0) *
                  (X (im1, j0) * X (r2, j0)) * (X (im1, j0) * X (r3, j0)) *
                  (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                  ∏ i ∈ ((F.erase r1).erase r2).erase r3, X (i, j0) ∈
                  chessboardSRIdeal k (2 * p) n ^ (1 + 1 + 1 + (t - p - 1) + (p - 2)) := by
                rw [pow_add, pow_add, pow_add, pow_add, pow_one]
                refine Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul
                  (Ideal.mul_mem_mul ?_ ?_) ?_) (Ideal.pow_mem_pow hpair01 _))
                  (prod_col_even_mem_chessboardSRIdeal_pow j0 hF3_card)
                · exact X_mul_X_mem_chessboardSRIdeal k
                    (fun h ↦ hr1_ne (congrArg Prod.fst h).symm) (Or.inr rfl)
                · exact X_mul_X_mem_chessboardSRIdeal k
                    (fun h ↦ hr2_ne (congrArg Prod.fst h).symm) (Or.inr rfl)
                · exact X_mul_X_mem_chessboardSRIdeal k
                    (fun h ↦ hr3_ne (congrArg Prod.fst h).symm) (Or.inr rfl)
              rwa [show 1 + 1 + 1 + (t - p - 1) + (p - 2) = t by omega] at hmem
            · have hrew : (X x : MvPolynomial (Fin (2 * p) × Fin n) k) *
                  (X (im1, j0) ^ 2 * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                    ∏ i ∈ F, X (i, j0)) =
                  (X (x.1, j0) * X (im1, j0)) * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                    (X (im1, j0) * ∏ i ∈ F, X (i, j0)) := by
                rw [show x = (x.1, j0) from Prod.ext rfl hx2]
                ring
              rw [hrew, hF_full]
              have hmem : (X (x.1, j0) : MvPolynomial (Fin (2 * p) × Fin n) k) * X (im1, j0) *
                  (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) * ∏ i : Fin (2 * p), X (i, j0) ∈
                  chessboardSRIdeal k (2 * p) n ^ (1 + (t - p - 1) + p) := by
                rw [pow_add, pow_add, pow_one]
                refine Ideal.mul_mem_mul (Ideal.mul_mem_mul ?_ (Ideal.pow_mem_pow hpair01 _))
                  huniv_pow
                exact X_mul_X_mem_chessboardSRIdeal k
                  (fun h ↦ hx1 (congrArg Prod.fst h)) (Or.inr rfl)
              rwa [show 1 + (t - p - 1) + p = t by omega] at hmem
          · by_cases hx1 : x.1 = im1
            · have hrew : (X x : MvPolynomial (Fin (2 * p) × Fin n) k) *
                  (X (im1, j0) ^ 2 * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                    ∏ i ∈ F, X (i, j0)) =
                  (X (im1, x.2) * X (im1, j0)) * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                    (X (im1, j0) * ∏ i ∈ F, X (i, j0)) := by
                rw [show x = (im1, x.2) from Prod.ext hx1 rfl]
                ring
              rw [hrew, hF_full]
              have hmem : (X (im1, x.2) : MvPolynomial (Fin (2 * p) × Fin n) k) * X (im1, j0) *
                  (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) * ∏ i : Fin (2 * p), X (i, j0) ∈
                  chessboardSRIdeal k (2 * p) n ^ (1 + (t - p - 1) + p) := by
                rw [pow_add, pow_add, pow_one]
                refine Ideal.mul_mem_mul (Ideal.mul_mem_mul ?_ (Ideal.pow_mem_pow hpair01 _))
                  huniv_pow
                exact X_mul_X_mem_chessboardSRIdeal k
                  (fun h ↦ hx2 (congrArg Prod.snd h)) (Or.inl rfl)
              rwa [show 1 + (t - p - 1) + p = t by omega] at hmem
            · have hxF : x.1 ∈ F := Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩
              have hF1_card : (F.erase x.1).card = 2 * p - 2 := by
                rw [Finset.card_erase_of_mem hxF, hF_card]; omega
              obtain ⟨r1, hr1⟩ :=
                Finset.card_pos.mp (by rw [hF1_card]; omega : 0 < (F.erase x.1).card)
              have hF2_card : ((F.erase x.1).erase r1).card = 2 * p - 3 := by
                rw [Finset.card_erase_of_mem hr1, hF1_card]; omega
              obtain ⟨r2, hr2⟩ :=
                Finset.card_pos.mp (by rw [hF2_card]; omega : 0 < ((F.erase x.1).erase r1).card)
              have hF3_card : (((F.erase x.1).erase r1).erase r2).card = 2 * (p - 2) := by
                rw [Finset.card_erase_of_mem hr2, hF2_card]; omega
              have hr1_ne : r1 ≠ im1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1
              have hr2_ne : r2 ≠ im1 :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr2).2).2).1
              have hprod_split : (∏ i ∈ F, (X (i, j0) : MvPolynomial (Fin (2 * p) × Fin n) k)) =
                  X (x.1, j0) * X (r1, j0) * X (r2, j0) *
                    ∏ i ∈ ((F.erase x.1).erase r1).erase r2, X (i, j0) := by
                rw [← Finset.mul_prod_erase F _ hxF,
                  ← Finset.mul_prod_erase (F.erase x.1) _ hr1,
                  ← Finset.mul_prod_erase ((F.erase x.1).erase r1) _ hr2]
                ring
              have hrew : (X x : MvPolynomial (Fin (2 * p) × Fin n) k) *
                  (X (im1, j0) ^ 2 * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                    ∏ i ∈ F, X (i, j0)) =
                  (X x * X (x.1, j0)) * (X (im1, j0) * X (r1, j0)) *
                    (X (im1, j0) * X (r2, j0)) * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                    ∏ i ∈ ((F.erase x.1).erase r1).erase r2, X (i, j0) := by
                rw [hprod_split]
                ring
              rw [hrew]
              have hmem : (X x : MvPolynomial (Fin (2 * p) × Fin n) k) * X (x.1, j0) *
                  (X (im1, j0) * X (r1, j0)) * (X (im1, j0) * X (r2, j0)) *
                  (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                  ∏ i ∈ ((F.erase x.1).erase r1).erase r2, X (i, j0) ∈
                  chessboardSRIdeal k (2 * p) n ^ (1 + 1 + 1 + (t - p - 1) + (p - 2)) := by
                rw [pow_add, pow_add, pow_add, pow_add, pow_one]
                refine Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul
                  (Ideal.mul_mem_mul ?_ ?_) ?_) (Ideal.pow_mem_pow hpair01 _))
                  (prod_col_even_mem_chessboardSRIdeal_pow j0 hF3_card)
                · exact X_mul_X_mem_chessboardSRIdeal k
                    (fun h ↦ hx2 (congrArg Prod.snd h)) (Or.inl rfl)
                · exact X_mul_X_mem_chessboardSRIdeal k
                    (fun h ↦ hr1_ne (congrArg Prod.fst h).symm) (Or.inr rfl)
                · exact X_mul_X_mem_chessboardSRIdeal k
                    (fun h ↦ hr2_ne (congrArg Prod.fst h).symm) (Or.inr rfl)
              rwa [show 1 + 1 + 1 + (t - p - 1) + (p - 2) = t by omega] at hmem
        have hcol : (chessboardSRIdeal k (2 * p) n ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin (2 * p) × Fin n) k)) =
            coordVarIdeal k Set.univ := by
          rw [coordVarIdeal_univ]
          exact colon_monomial_eq_idealOfVars_of_le hpow_mon hs_not hle_ideal
        have hP : coordVarIdeal k (Set.univ : Set (Fin (2 * p) × Fin n)) ∈
            (chessboardSRIdeal k (2 * p) n ^ t).associatedPrimes :=
          (hpow_mon.mem_associatedPrimes_iff_exists_monomial_colon Set.univ).mpr ⟨s, hcol⟩
        have hs_hom : (monomial s (1 : k)).IsHomogeneous (2 * t - 1) := by
          rw [← hs_deg]
          exact isHomogeneous_monomial_one' (R := k) s
        exact vNumber_le_of_isHomogeneous_colon_eq hP hs_hom hcol
    · have hp1 : 1 ≤ p := by omega
      have hpt : p + 1 ≤ t := by omega
      let i0 : Fin (2 * p + 1) := ⟨0, by omega⟩
      let i1 : Fin (2 * p + 1) := ⟨1, by omega⟩
      let j0 : Fin n := ⟨0, by omega⟩
      let s : (Fin (2 * p + 1) × Fin n) →₀ ℕ :=
        (t - p - 1) • (Finsupp.single (i0, j0) 1 + Finsupp.single (i1, j0) 1) +
          ∑ i : Fin (2 * p + 1), Finsupp.single (i, j0) 1
      have hs_deg : s.sum (fun _ e ↦ e) = 2 * t - 1 := by
        rw [sum_monomial_add_eq, sum_monomial_nsmul_eq, sum_monomial_add_eq,
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sum_single_one_deg,
          Finset.card_univ, Fintype.card_fin]
        omega
      have hs_not : monomial s (1 : k) ∉ chessboardSRIdeal k (2 * p + 1) n ^ t :=
        monomial_notMem_of_sum_lt_alphaDeg
          (by rw [hs_deg, alphaDeg_chessboardSRIdeal_pow (by omega) hmn (by omega) t]; omega)
      have hmon_eq : monomial s (1 : k) =
          ((X (i0, j0) : MvPolynomial (Fin (2 * p + 1) × Fin n) k) * X (i1, j0)) ^ (t - p - 1) *
            ∏ i : Fin (2 * p + 1), X (i, j0) := by
        dsimp only [s]
        rw [← one_mul (1 : k), ← monomial_mul_monomial, monomial_nsmul_one, ← one_mul (1 : k),
          ← monomial_mul_monomial, ← X, ← X, prod_X_eq_monomial]
        simp only [mul_one]
      have hpair01 : (X (i0, j0) : MvPolynomial (Fin (2 * p + 1) × Fin n) k) * X (i1, j0) ∈
          chessboardSRIdeal k (2 * p + 1) n :=
        X_mul_X_mem_chessboardSRIdeal k (by simp [i0, i1, Fin.ext_iff]) (Or.inr rfl)
      have hle_ideal : idealOfVars (Fin (2 * p + 1) × Fin n) k ≤
          (chessboardSRIdeal k (2 * p + 1) n ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin (2 * p + 1) × Fin n) k)) := by
        rw [Ideal.span_le]
        rintro _ ⟨x, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, hmon_eq]
        have her_card : (Finset.univ.erase x.1).card = 2 * p := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        by_cases hx2 : x.2 = j0
        · obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by rw [her_card]; omega :
            0 < (Finset.univ.erase x.1).card)
          have h1_card : ((Finset.univ.erase x.1).erase r1).card = 2 * p - 1 := by
            rw [Finset.card_erase_of_mem hr1, her_card]
          obtain ⟨r2, hr2⟩ := Finset.card_pos.mp (by rw [h1_card]; omega :
            0 < ((Finset.univ.erase x.1).erase r1).card)
          have h2_card : (((Finset.univ.erase x.1).erase r1).erase r2).card = 2 * (p - 1) := by
            rw [Finset.card_erase_of_mem hr2, h1_card]; omega
          have hr1_ne : r1 ≠ x.1 := (Finset.mem_erase.mp hr1).1
          have hr2_ne : r2 ≠ x.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2).2).1
          have hprod_split :
              (∏ i : Fin (2 * p + 1), (X (i, j0) : MvPolynomial (Fin (2 * p + 1) × Fin n) k)) =
                X (x.1, j0) * X (r1, j0) * X (r2, j0) *
                  ∏ i ∈ ((Finset.univ.erase x.1).erase r1).erase r2, X (i, j0) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x.1),
              ← Finset.mul_prod_erase (Finset.univ.erase x.1) _ hr1,
              ← Finset.mul_prod_erase ((Finset.univ.erase x.1).erase r1) _ hr2]
            ring
          have hrew : (X x : MvPolynomial (Fin (2 * p + 1) × Fin n) k) *
              ((X (i0, j0) * X (i1, j0)) ^ (t - p - 1) * ∏ i : Fin (2 * p + 1), X (i, j0)) =
              (X (x.1, j0) * X (r1, j0)) * (X (x.1, j0) * X (r2, j0)) *
                (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                ∏ i ∈ ((Finset.univ.erase x.1).erase r1).erase r2, X (i, j0) := by
            rw [show x = (x.1, j0) from Prod.ext rfl hx2, hprod_split]
            ring
          rw [hrew]
          have hmem : (X (x.1, j0) : MvPolynomial (Fin (2 * p + 1) × Fin n) k) * X (r1, j0) *
              (X (x.1, j0) * X (r2, j0)) * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
              ∏ i ∈ ((Finset.univ.erase x.1).erase r1).erase r2, X (i, j0) ∈
              chessboardSRIdeal k (2 * p + 1) n ^ (1 + 1 + (t - p - 1) + (p - 1)) := by
            rw [pow_add, pow_add, pow_add, pow_one]
            refine Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul ?_ ?_)
              (Ideal.pow_mem_pow hpair01 _))
              (prod_col_even_mem_chessboardSRIdeal_pow j0 h2_card)
            · exact X_mul_X_mem_chessboardSRIdeal k
                (fun h ↦ hr1_ne (congrArg Prod.fst h).symm) (Or.inr rfl)
            · exact X_mul_X_mem_chessboardSRIdeal k
                (fun h ↦ hr2_ne (congrArg Prod.fst h).symm) (Or.inr rfl)
          rwa [show 1 + 1 + (t - p - 1) + (p - 1) = t by omega] at hmem
        · have hprod_split :
              (∏ i : Fin (2 * p + 1), (X (i, j0) : MvPolynomial (Fin (2 * p + 1) × Fin n) k)) =
                X (x.1, j0) * ∏ i ∈ Finset.univ.erase x.1, X (i, j0) :=
            (Finset.mul_prod_erase Finset.univ (fun i ↦ (X (i, j0) : MvPolynomial _ k))
              (Finset.mem_univ x.1)).symm
          have hrew : (X x : MvPolynomial (Fin (2 * p + 1) × Fin n) k) *
              ((X (i0, j0) * X (i1, j0)) ^ (t - p - 1) * ∏ i : Fin (2 * p + 1), X (i, j0)) =
              (X x * X (x.1, j0)) * (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
                ∏ i ∈ Finset.univ.erase x.1, X (i, j0) := by
            rw [hprod_split]
            ring
          rw [hrew]
          have hmem : (X x : MvPolynomial (Fin (2 * p + 1) × Fin n) k) * X (x.1, j0) *
              (X (i0, j0) * X (i1, j0)) ^ (t - p - 1) *
              ∏ i ∈ Finset.univ.erase x.1, X (i, j0) ∈
              chessboardSRIdeal k (2 * p + 1) n ^ (1 + (t - p - 1) + p) := by
            rw [pow_add, pow_add, pow_one]
            refine Ideal.mul_mem_mul (Ideal.mul_mem_mul ?_ (Ideal.pow_mem_pow hpair01 _))
              (prod_col_even_mem_chessboardSRIdeal_pow j0 her_card)
            exact X_mul_X_mem_chessboardSRIdeal k
              (fun h ↦ hx2 (congrArg Prod.snd h)) (Or.inl rfl)
          rwa [show 1 + (t - p - 1) + p = t by omega] at hmem
      have hcol : (chessboardSRIdeal k (2 * p + 1) n ^ t).colon
          ({monomial s (1 : k)} : Set (MvPolynomial (Fin (2 * p + 1) × Fin n) k)) =
          coordVarIdeal k Set.univ := by
        rw [coordVarIdeal_univ]
        exact colon_monomial_eq_idealOfVars_of_le hpow_mon hs_not hle_ideal
      have hP : coordVarIdeal k (Set.univ : Set (Fin (2 * p + 1) × Fin n)) ∈
          (chessboardSRIdeal k (2 * p + 1) n ^ t).associatedPrimes :=
        (hpow_mon.mem_associatedPrimes_iff_exists_monomial_colon Set.univ).mpr ⟨s, hcol⟩
      have hs_hom : (monomial s (1 : k)).IsHomogeneous (2 * t - 1) := by
        rw [← hs_deg]
        exact isHomogeneous_monomial_one' (R := k) s
      exact vNumber_le_of_isHomogeneous_colon_eq hP hs_hom hcol
  exact le_antisymm hle hge

/-- Unified `v`-number formula for ordinary powers `chessboardSRIdeal k m n ^ t` across all
parameters `1 ≤ m ≤ n` and `2 ≤ t`. -/
theorem vNumber_chessboardSRIdeal_pow {k : Type*} [Field k] {m n t : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) :
    vNumber (chessboardSRIdeal k m n ^ t) =
      if m = 1 ∧ n = 1 then 0 else if 4 ≤ m ∧ 2 * t ≤ m then m else 2 * t - 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    by_cases hn1 : n = 1
    · subst hn1; simp [vNumber_chessboardSRIdeal_one_one_pow (by omega : 1 ≤ t)]
    · simp [hn1, vNumber_chessboardSRIdeal_one_pow (by omega : 2 ≤ n) (by omega : 1 ≤ t)]
  · by_cases htm : 2 * t ≤ m
    · have hm4 : 4 ≤ m := by omega
      simp [hm1, hm4, htm, vNumber_chessboardSRIdeal_pow_le_half hm4 hmn ht htm]
    · simp [hm1, htm, vNumber_chessboardSRIdeal_pow_ge_half (t := t) (by omega) hmn (by omega)]

end LargePowers

end Papers.arxiv_2609_37112
end
