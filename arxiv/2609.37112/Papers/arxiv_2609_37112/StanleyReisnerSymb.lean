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

public import Mathlib.Algebra.Order.Floor.Div
public import Papers.arxiv_2609_37112.ChessboardComplex

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# v-Number of Symbolic Powers of Chessboard Stanley–Reisner Ideals

This module establishes exact formulas for the `v`-number `MvPolynomial.vNumber` of the minimal
symbolic powers `(chessboardSRIdeal k m n).minimalSymbolicPow t` of the Stanley–Reisner ideal of
the chessboard complex `chessboardComplex m n` over any field `k` under standard Lean axioms.

## Main declarations

- `cConst`, `dConst`, `gammaSR`: the combinatorial constants
  $c_{m,n} = m(n - m) + \binom{m}{2}$, $d_{m,n} = m - 1$ (if $m = n$) or $m$ (if $m < n$), and
  $\Gamma_{m,n,t} = t - 1 + \max\{d_{m,n}, \lceil (t - 1 + c_{m,n}) / (n - 1) \rceil\}$.
- `vNumber_chessboardSRIdeal_one_one_minimalSymbolicPow`,
  `vNumber_chessboardSRIdeal_one_minimalSymbolicPow`: boundary formulas for $m = n = 1$ and
  $m = 1$, $n \ge 2$, valid for all $t \ge 1$.
- `lowbound1_chessboardSRIdeal_minimalSymbolicPow`: the lower bound
  `gammaSR m n t ≤ vNumber ((chessboardSRIdeal k m n).minimalSymbolicPow t)` for `2 ≤ m ≤ n`
  and `2 ≤ t`.
- `vNumber_chessboardSRIdeal_minimalSymbolicPow`: the exact formula
  `vNumber ((chessboardSRIdeal k m n).minimalSymbolicPow t) = gammaSR m n t` for `2 ≤ m ≤ n`
  and `2 ≤ t`.
- `vNumber_chessboardSRIdeal_minimalSymbolicPow_of_one_le`: unified formula across all
  `1 ≤ m ≤ n` and `2 ≤ t`.

## Source correspondence

Formalizes Introduction Theorem 3 and the symbolic-powers part of Section 3
of `arXiv:2609.37112v1` (`vnumberchessboard.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37112

open MvPolynomial

/-! ### 1. Combinatorial constants and arithmetic helpers -/

section Constants

/-- Combinatorial offset `m * (n - m) + Nat.choose m 2` appearing in the symbolic-power
`v`-number formula for chessboard Stanley–Reisner ideals. -/
def cConst (m n : ℕ) : ℕ :=
  m * (n - m) + Nat.choose m 2

/-- Definitional expansion of `cConst`. -/
lemma cConst_def (m n : ℕ) :
    cConst m n = m * (n - m) + Nat.choose m 2 := rfl

/-- Boundary degree constant `m - 1` when `m = n` and `m` when `m ≠ n`. -/
def dConst (m n : ℕ) : ℕ :=
  if m = n then m - 1 else m

/-- Definitional expansion of `dConst`. -/
lemma dConst_def (m n : ℕ) :
    dConst m n = if m = n then m - 1 else m := rfl

/-- Exact formula `t - 1 + max (dConst m n) ((t - 1 + cConst m n) ⌈/⌉ (n - 1))` for the
`v`-number of `(chessboardSRIdeal k m n).minimalSymbolicPow t` when `2 ≤ m ≤ n` and `2 ≤ t`. -/
def gammaSR (m n t : ℕ) : ℕ :=
  t - 1 + max (dConst m n) ((t - 1 + cConst m n) ⌈/⌉ (n - 1))

/-- Definitional expansion of `gammaSR`. -/
lemma gammaSR_def (m n t : ℕ) :
    gammaSR m n t =
      t - 1 + max (dConst m n) ((t - 1 + cConst m n) ⌈/⌉ (n - 1)) := rfl

private lemma exists_fun_le_sum_eq {κ : Type*} (u : Finset κ) (cap : κ → ℕ) (K : ℕ)
    (hK : K ≤ ∑ x ∈ u, cap x) :
    ∃ f : κ → ℕ, (∀ x ∈ u, f x ≤ cap x) ∧ ∑ x ∈ u, f x = K := by
  classical
  induction u using Finset.induction generalizing K with
  | empty =>
    rw [Finset.sum_empty, Nat.le_zero] at hK
    subst hK
    exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), rfl⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hK
    let c := min (cap a) K
    have hc_le_cap : c ≤ cap a := min_le_left _ _
    have hc_le_K : c ≤ K := min_le_right _ _
    have hK_rem : K - c ≤ ∑ x ∈ s, cap x := by
      have hc_eq : c = cap a ∨ c = K := min_choice (cap a) K
      omega
    obtain ⟨g, hg_le, hg_sum⟩ := ih (K - c) hK_rem
    refine ⟨fun x ↦ if x = a then c else g x, ?_, ?_⟩
    · intro x hx
      dsimp only
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · rw [ite_eq_left rfl]
        exact hc_le_cap
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        rw [ite_eq_right hxa]
        exact hg_le x hxs
    · rw [Finset.sum_insert ha, ite_eq_left rfl]
      have hsum_eq : ∑ x ∈ s, (if x = a then c else g x) = ∑ x ∈ s, g x :=
        Finset.sum_congr rfl fun x hx ↦ ite_eq_right (fun (h : x = a) ↦ ha (h ▸ hx))
      rw [hsum_eq, hg_sum]
      omega

end Constants

/-! ### 2. Associated primes and colon reductions for symbolic powers -/

section SymbolicHelpers

private lemma associatedPrimes_minimalSymbolicPow_subset {V k : Type*} [Field k] [Finite V]
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) {t : ℕ} (ht : 1 ≤ t) :
    (J.minimalSymbolicPow t).associatedPrimes ⊆ J.associatedPrimes := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro P hP
  have hmon : IsMonomialIdeal (J.minimalSymbolicPow t) :=
    hJ.isMonomialIdeal_minimalSymbolicPow t
  obtain ⟨_, m, hm_col⟩ := hmon.exists_monomial_colon_eq_of_mem_associatedPrimes hP
  let s : Finset (Set V) := Finset.univ.filter fun T ↦ coordVarIdeal k T ∈ J.associatedPrimes
  have hpow_eq : J.minimalSymbolicPow t = s.inf fun T ↦ coordVarIdeal k T ^ t := by
    rw [hJ.minimalSymbolicPow_eq_iInf_associatedPrimes t]
    refine le_antisymm (Finset.le_inf fun T hT ↦ ?_) (le_iInf₂ fun Q hQ ↦ ?_)
    · exact iInf₂_le (coordVarIdeal k T) (Finset.mem_filter.mp hT).2
    · have hQ_eq : Q = coordVarIdeal k (coordVarSet Q) :=
        hJ.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
          (Ideal.ideal_associatedPrimes_eq_quotient J ▸ hQ)
      have hmem : coordVarSet Q ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_eq ▸ hQ⟩
      exact (Finset.inf_le hmem).trans (hQ_eq ▸ le_rfl)
  have hcol_eq : P = s.inf fun T ↦ (coordVarIdeal k T ^ t).colon
      ({monomial m (1 : k)} : Set (MvPolynomial V k)) := by
    rw [← hm_col, hpow_eq]
    ext r
    simp only [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_finsetInf]
  obtain ⟨T, hT, hTle⟩ := (Ideal.IsPrime.inf_le' hP.1).mp hcol_eq.symm.le
  have hTeq : (coordVarIdeal k T ^ t).colon
      ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P :=
    le_antisymm hTle (hcol_eq ▸ Finset.inf_le hT)
  have hnot : monomial m (1 : k) ∉ coordVarIdeal k T ^ t := fun hmem ↦
    hP.1.ne_top (hTeq ▸ eq_top_iff.mpr fun r _ ↦ Submodule.mem_colon_singleton.mpr
      (smul_eq_mul r _ ▸ (coordVarIdeal k T ^ t).mul_mem_left r hmem))
  have hprim := (isPPrimary_coordVarIdeal_pow (V := V) (R := k) T ht).colon_singleton_of_notMem hnot
  have hP_eq : P = coordVarIdeal k T := by
    rw [← hP.1.radical, ← hTeq, hprim.radical_eq]
  exact hP_eq ▸ (Finset.mem_filter.mp hT).2

private lemma chessboardSRIdeal_ne_top (k : Type*) [Field k] {m n : ℕ} (hmn : m ≤ n) :
    chessboardSRIdeal k m n ≠ ⊤ := by
  have hQ : coordVarIdeal k (rookGraph (rookEmbedding hmn) : Set (Fin m × Fin n))ᶜ ∈
      (chessboardSRIdeal k m n).minimalPrimes :=
    (isSquarefreeMonomialIdeal_chessboardSRIdeal k m n).associatedPrimes_eq_minimalPrimes ▸
      (mem_associatedPrimes_chessboardSRIdeal_iff hmn).mpr ⟨rookEmbedding hmn, rfl⟩
  exact ne_top_of_le_ne_top hQ.isPrime.ne_top hQ.le

private lemma le_vNumber_chessboardSRIdeal_minimalSymbolicPow {k : Type*} [Field k]
    {m n t c : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hbound : ∀ (q : Fin m ↪ Fin n) (s : Fin m × Fin n →₀ ℕ),
      coordVarDeg (rookGraph q : Set (Fin m × Fin n))ᶜ s = t - 1 →
      (∀ q' : Fin m ↪ Fin n, q' ≠ q → t ≤ coordVarDeg (rookGraph q' : Set (Fin m × Fin n))ᶜ s) →
      c ≤ s.sum fun _ e ↦ e) :
    c ≤ vNumber ((chessboardSRIdeal k m n).minimalSymbolicPow t) := by
  let J := chessboardSRIdeal k m n
  have hJ_sqf : IsSquarefreeMonomialIdeal J := isSquarefreeMonomialIdeal_chessboardSRIdeal k m n
  have hJ_ne : J ≠ ⊥ := chessboardSRIdeal_ne_bot k hm hmn hn
  have hJt_ne_top : J.minimalSymbolicPow t ≠ ⊤ :=
    (Ideal.minimalSymbolicPow_ne_top_iff (by omega)).mpr (chessboardSRIdeal_ne_top k hmn)
  have hJt_mon : IsMonomialIdeal (J.minimalSymbolicPow t) :=
    hJ_sqf.isMonomialIdeal_minimalSymbolicPow t
  have hne : ({d : ℕ | ∃ P ∈ (J.minimalSymbolicPow t).associatedPrimes,
      ∃ s : Fin m × Fin n →₀ ℕ, s.sum (fun _ e ↦ e) = d ∧
        (J.minimalSymbolicPow t).colon ({monomial s (1 : k)} :
          Set (MvPolynomial (Fin m × Fin n) k)) = P}).Nonempty := by
    have : Nontrivial (MvPolynomial (Fin m × Fin n) k ⧸ J.minimalSymbolicPow t) :=
      Ideal.Quotient.nontrivial_iff.mpr hJt_ne_top
    have : IsNoetherianRing (MvPolynomial (Fin m × Fin n) k) := MvPolynomial.isNoetherianRing
    have hass : (J.minimalSymbolicPow t).associatedPrimes.Nonempty := by
      rw [Ideal.ideal_associatedPrimes_eq_quotient]
      exact associatedPrimes.nonempty _ _
    obtain ⟨P, hP⟩ := hass
    obtain ⟨_, s, hcol⟩ := hJt_mon.exists_monomial_colon_eq_of_mem_associatedPrimes hP
    exact ⟨s.sum fun _ e ↦ e, P, hP, s, rfl, hcol⟩
  rw [vNumber_eq_sInf_monomial hJt_mon]
  refine le_csInf hne ?_
  rintro d ⟨P, hP, s, rfl, hcol⟩
  have hP_J : P ∈ J.associatedPrimes := associatedPrimes_minimalSymbolicPow_subset hJ_sqf ht hP
  obtain ⟨q, rfl⟩ := (mem_associatedPrimes_chessboardSRIdeal_iff hmn).mp hP_J
  have hc :=
    (hJ_sqf.colon_minimalSymbolicPow_monomial_eq_coordVarIdeal_iff ht hJ_ne hP_J rfl).mp hcol
  refine hbound q s hc.1 fun q' hq' ↦ ?_
  have hQ : coordVarIdeal k (rookGraph q' : Set (Fin m × Fin n))ᶜ ∈ J.associatedPrimes :=
    (mem_associatedPrimes_chessboardSRIdeal_iff hmn).mpr ⟨q', rfl⟩
  have hQne : coordVarIdeal k (rookGraph q' : Set (Fin m × Fin n))ᶜ ≠
      coordVarIdeal k (rookGraph q : Set (Fin m × Fin n))ᶜ :=
    fun h ↦ hq' (coordVarIdeal_rookGraph_compl_inj.mp h)
  obtain ⟨S, hSQ, hdegS⟩ := hc.2 _ hQ hQne
  have hSQ' : S = (rookGraph q' : Set (Fin m × Fin n))ᶜ := by
    simpa using congr_arg coordVarSet hSQ.symm
  exact hSQ' ▸ hdegS

private lemma vNumber_chessboardSRIdeal_minimalSymbolicPow_le {k : Type*} [Field k]
    {m n t : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 2 ≤ n) (ht : 1 ≤ t)
    (q₀ : Fin m ↪ Fin n) (s : Fin m × Fin n →₀ ℕ)
    (hdeg : coordVarDeg (rookGraph q₀ : Set (Fin m × Fin n))ᶜ s = t - 1)
    (hother : ∀ q : Fin m ↪ Fin n, q ≠ q₀ →
      t ≤ coordVarDeg (rookGraph q : Set (Fin m × Fin n))ᶜ s) :
    vNumber ((chessboardSRIdeal k m n).minimalSymbolicPow t) ≤ s.sum fun _ e ↦ e := by
  let J := chessboardSRIdeal k m n
  have hJ_sqf : IsSquarefreeMonomialIdeal J := isSquarefreeMonomialIdeal_chessboardSRIdeal k m n
  have hJ_ne : J ≠ ⊥ := chessboardSRIdeal_ne_bot k hm hmn hn
  have hP_J : coordVarIdeal k (rookGraph q₀ : Set (Fin m × Fin n))ᶜ ∈ J.associatedPrimes :=
    (mem_associatedPrimes_chessboardSRIdeal_iff hmn).mpr ⟨q₀, rfl⟩
  have hcol : (J.minimalSymbolicPow t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) =
      coordVarIdeal k (rookGraph q₀ : Set (Fin m × Fin n))ᶜ := by
    refine (hJ_sqf.colon_minimalSymbolicPow_monomial_eq_coordVarIdeal_iff ht hJ_ne hP_J rfl).mpr
      ⟨hdeg, fun Q hQ hQP ↦ ?_⟩
    obtain ⟨q, rfl⟩ := (mem_associatedPrimes_chessboardSRIdeal_iff hmn).mp hQ
    have hqne : q ≠ q₀ := fun h ↦ hQP (h ▸ rfl)
    exact ⟨(rookGraph q : Set (Fin m × Fin n))ᶜ, rfl, hother q hqne⟩
  have hP_ass : coordVarIdeal k (rookGraph q₀ : Set (Fin m × Fin n))ᶜ ∈
      (J.minimalSymbolicPow t).associatedPrimes :=
    ((hJ_sqf.isMonomialIdeal_minimalSymbolicPow t).mem_associatedPrimes_iff_exists_monomial_colon
      _).mpr ⟨s, hcol⟩
  have hhom : (monomial s (1 : k)).IsHomogeneous (s.sum fun _ e ↦ e) :=
    isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum])
  exact vNumber_le_of_isHomogeneous_colon_eq hP_ass hhom hcol

end SymbolicHelpers

/-! ### 3. Boundary cases (`m = 1`) -/

section Boundary

/-- For `m = n = 1` and `1 ≤ t`, `vNumber ((chessboardSRIdeal k 1 1).minimalSymbolicPow t) = 0`. -/
theorem vNumber_chessboardSRIdeal_one_one_minimalSymbolicPow {k : Type*} [Field k] {t : ℕ}
    (ht : 1 ≤ t) :
    vNumber ((chessboardSRIdeal k 1 1).minimalSymbolicPow t) = 0 := by
  have : (⊥ : Ideal (MvPolynomial (Fin 1 × Fin 1) k)).IsPrime := Ideal.isPrime_bot
  have hpow : (⊥ : Ideal (MvPolynomial (Fin 1 × Fin 1) k)).minimalSymbolicPow t = ⊥ := by
    rw [Ideal.minimalSymbolicPow_of_isPrime]
    exact le_bot_iff.mp (Ideal.symbolicPow_le_self (by omega))
  rw [chessboardSRIdeal_one_one_eq_bot, hpow, vNumber_bot]

/-- For `m = 1`, `2 ≤ n`, and `1 ≤ t`,
`vNumber ((chessboardSRIdeal k 1 n).minimalSymbolicPow t) = t + (t - 1) ⌈/⌉ (n - 1)`. -/
theorem vNumber_chessboardSRIdeal_one_minimalSymbolicPow {k : Type*} [Field k] {n t : ℕ}
    (hn : 2 ≤ n) (ht : 1 ≤ t) :
    vNumber ((chessboardSRIdeal k 1 n).minimalSymbolicPow t) = t + (t - 1) ⌈/⌉ (n - 1) := by
  have hge : t + (t - 1) ⌈/⌉ (n - 1) ≤
      vNumber ((chessboardSRIdeal k 1 n).minimalSymbolicPow t) := by
    refine le_vNumber_chessboardSRIdeal_minimalSymbolicPow le_rfl (by omega) hn ht
      fun q s hdeg hother ↦ ?_
    have hineq : ∀ j ∈ Finset.univ.erase (q 0), s (0, j) + 1 ≤ s (0, q 0) := by
      intro j hj
      have hjne : j ≠ q 0 := (Finset.mem_erase.mp hj).1
      let qj : Fin 1 ↪ Fin n := ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
      have hqjne : qj ≠ q := fun h ↦ hjne (DFunLike.congr_fun h 0)
      have hqj := hother qj hqjne
      have hsum_q := coordVarDeg_rookGraph_compl q s
      have hsum_qj := coordVarDeg_rookGraph_compl qj s
      rw [Fin.sum_univ_one] at hsum_q hsum_qj
      change coordVarDeg (rookGraph qj : Set (Fin 1 × Fin n))ᶜ s + s (0, j) =
        s.sum fun _ e ↦ e at hsum_qj
      omega
    have hsum_le : ∑ j ∈ Finset.univ.erase (q 0), (s (0, j) + 1) ≤
        ∑ _j ∈ Finset.univ.erase (q 0), s (0, q 0) :=
      Finset.sum_le_sum hineq
    have hcard : (Finset.univ.erase (q 0)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hdeg_sum : ∑ j ∈ Finset.univ.erase (q 0), s (0, j) = t - 1 := by
      rw [← hdeg, coordVarDeg_rookGraph_compl_eq_sum, Fin.sum_univ_one]
      rw [← Finset.sum_erase_add Finset.univ (fun j ↦ if j = q 0 then 0 else s (0, j))
        (Finset.mem_univ (q 0)), ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact (ite_eq_right (Finset.mem_erase.mp hj).1).symm
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const,
      smul_eq_mul, hcard, hdeg_sum] at hsum_le
    have hceil : (t - 1 + (n - 1)) ⌈/⌉ (n - 1) ≤ s (0, q 0) :=
      (ceilDiv_le_iff_le_mul (by omega)).mpr hsum_le
    have hceil_eq : 1 + (t - 1) ⌈/⌉ (n - 1) = (t - 1 + (n - 1)) ⌈/⌉ (n - 1) := by
      rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
      have hpos : 0 < n - 1 := by omega
      rw [show t - 1 + (n - 1) + (n - 1) - 1 = (t - 1 + (n - 1) - 1) + (n - 1) by omega,
        Nat.add_div_right _ hpos]
      omega
    have hsum_s := coordVarDeg_rookGraph_compl q s
    rw [Fin.sum_univ_one, hdeg] at hsum_s
    omega
  have hle : vNumber ((chessboardSRIdeal k 1 n).minimalSymbolicPow t) ≤
      t + (t - 1) ⌈/⌉ (n - 1) := by
    let q₀ : Fin 1 ↪ Fin n := rookEmbedding (by omega : 1 ≤ n)
    let α₀ : ℕ := 1 + (t - 1) ⌈/⌉ (n - 1)
    let u : Finset (Fin 1 × Fin n) := Finset.univ \ rookGraph q₀
    have hu_card : u.card = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, one_mul, rookGraph_card]
    have hK : t - 1 ≤ ∑ _x ∈ u, (α₀ - 1) := by
      rw [Finset.sum_const, smul_eq_mul, hu_card]
      exact (ceilDiv_le_iff_le_mul (by omega)).mp (by dsimp [α₀]; omega)
    obtain ⟨f, hf_le, hf_sum⟩ := exists_fun_le_sum_eq u (fun _ ↦ α₀ - 1) (t - 1) hK
    let s : Fin 1 × Fin n →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun x ↦ if x ∈ rookGraph q₀ then α₀ else f x)
        (fun x _ ↦ Finset.mem_univ x)
    have hs_apply (x : Fin 1 × Fin n) : s x = if x ∈ rookGraph q₀ then α₀ else f x := rfl
    have hdeg_q₀ : coordVarDeg (rookGraph q₀ : Set (Fin 1 × Fin n))ᶜ s = t - 1 := by
      rw [coordVarDeg_eq_sum_fintype]
      have hcongr : (∑ x : Fin 1 × Fin n,
          if x ∈ (rookGraph q₀ : Set (Fin 1 × Fin n))ᶜ then s x else 0) =
          ∑ x ∈ u, f x := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun x : Fin 1 × Fin n ↦
            x ∈ (rookGraph q₀ : Set (Fin 1 × Fin n))ᶜ) = u := by
          ext x
          simp [u]
        rw [hfilt]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hs_apply, ite_eq_right (Finset.mem_sdiff.mp hx).2]
      rw [hcongr, hf_sum]
    have hother_q : ∀ q : Fin 1 ↪ Fin n, q ≠ q₀ →
        t ≤ coordVarDeg (rookGraph q : Set (Fin 1 × Fin n))ᶜ s := by
      intro q hqne
      have hq0ne : q 0 ≠ q₀ 0 := fun h ↦ hqne (DFunLike.ext _ _ fun i ↦ by
        rw [Fin.eq_zero i]; exact h)
      have hnot_mem : (0, q 0) ∉ rookGraph q₀ := by
        rw [mem_rookGraph_iff]
        exact hq0ne.symm
      have hu_mem : (0, q 0) ∈ u := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_mem⟩
      have hsq : s (0, q 0) ≤ α₀ - 1 := by
        rw [hs_apply, ite_eq_right hnot_mem]
        exact hf_le _ hu_mem
      have hsum_q₀ := coordVarDeg_rookGraph_compl q₀ s
      have hsum_q := coordVarDeg_rookGraph_compl q s
      rw [Fin.sum_univ_one, hdeg_q₀] at hsum_q₀
      rw [Fin.sum_univ_one] at hsum_q
      have hsq₀ : s (0, q₀ 0) = α₀ := by
        rw [hs_apply, ite_eq_left (mem_rookGraph_iff.mpr rfl)]
      omega
    have hv_le := vNumber_chessboardSRIdeal_minimalSymbolicPow_le (k := k) le_rfl
      (by omega : 1 ≤ n) hn ht q₀ s hdeg_q₀ hother_q
    have hsum_q₀ := coordVarDeg_rookGraph_compl q₀ s
    rw [Fin.sum_univ_one, hdeg_q₀, hs_apply, ite_eq_left (mem_rookGraph_iff.mpr rfl)] at hsum_q₀
    have hsum_val : s.sum (fun _ e ↦ e) = t + (t - 1) ⌈/⌉ (n - 1) := by
      dsimp [α₀] at hsum_q₀
      omega
    exact hsum_val ▸ hv_le
  exact le_antisymm hle hge

end Boundary

/-! ### 4. Lower bound for `2 ≤ m ≤ n` and `2 ≤ t` -/

section LowerBound

private lemma offDiag_card_fin (m : ℕ) :
    ((Finset.univ : Finset (Fin m)).offDiag).card = m * (m - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]

private lemma sum_offDiag_fst {m : ℕ} (f : Fin m → ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, f p.1 = (m - 1) * ∑ i : Fin m, f i := by
  have hfilt : (Finset.univ : Finset (Fin m)).offDiag =
      Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2 := by
    ext p
    simp [Finset.mem_offDiag]
  rw [hfilt, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∑ j : Fin m, (if i ≠ j then f i else 0) =
      ∑ _j ∈ Finset.univ.erase i, f i := by
    rw [← Finset.sum_erase_add Finset.univ (fun j ↦ if i ≠ j then f i else 0)
      (Finset.mem_univ i), ite_eq_right (not_not.mpr rfl), add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact ite_eq_left (Finset.mem_erase.mp hj).1.symm
  rw [hrow, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private lemma two_mul_sum_lt_eq_sum_offDiag {m : ℕ} {g : Fin m × Fin m → ℕ}
    (hg : ∀ i j : Fin m, g (i, j) = g (j, i)) :
    2 * ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), g p =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, g p := by
  let P_lt := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
  let P_gt := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1)
  have hdisj : Disjoint P_lt P_gt := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hunion : P_lt ∪ P_gt = (Finset.univ : Finset (Fin m)).offDiag := by
    ext p
    simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_iff_lt_or_gt]
  have hswap : ∑ p ∈ P_gt, g p = ∑ p ∈ P_lt, g p := by
    refine Finset.sum_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_inj.mp h
    · intro q hq
      exact ⟨Prod.swap q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
        Prod.swap_swap q⟩
    · intro p _
      exact hg p.1 p.2
  rw [← hunion, Finset.sum_union hdisj, hswap, two_mul]

private lemma sum_offDiag_symm_fst {m : ℕ} (f : Fin m → ℕ) :
    ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (f p.1 + f p.2) =
      2 * ((m - 1) * ∑ i : Fin m, f i) := by
  have hswap : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, f p.2 =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, f p.1 := by
    refine Finset.sum_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_offDiag.mp hp).2.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_inj.mp h
    · intro q hq
      exact ⟨Prod.swap q, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_offDiag.mp hq).2.2.symm⟩, Prod.swap_swap q⟩
    · intro _ _
      rfl
  rw [Finset.sum_add_distrib, hswap, sum_offDiag_fst, two_mul]

private lemma card_filter_lt_fin (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)).card = Nat.choose m 2 := by
  have h2 := two_mul_sum_lt_eq_sum_offDiag (m := m) (g := fun _ ↦ 1) (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, offDiag_card_fin] at h2
  rw [Nat.choose_two_right]
  omega

private lemma sum_lt_swap_eq_offDiag {m n : ℕ} (q : Fin m ↪ Fin n) (s : Fin m × Fin n →₀ ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (s (p.1, q p.2) + s (p.2, q p.1)) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, s (p.1, q p.2) := by
  have h2 := two_mul_sum_lt_eq_sum_offDiag (m := m)
    (g := fun p ↦ s (p.1, q p.2) + s (p.2, q p.1)) (fun i j ↦ Nat.add_comm _ _)
  have hswap : ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, s (p.2, q p.1) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, s (p.1, q p.2) := by
    refine Finset.sum_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_offDiag.mp hp).2.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_inj.mp h
    · intro q' hq'
      exact ⟨Prod.swap q', Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        (Finset.mem_offDiag.mp hq').2.2.symm⟩, Prod.swap_swap q'⟩
    · intro _ _
      rfl
  have h2' : 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (s (p.1, q p.2) + s (p.2, q p.1)) =
      2 * ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, s (p.1, q p.2) := by
    rw [h2, Finset.sum_add_distrib, hswap, two_mul]
  omega

private lemma swap_rook_ineq {m n t : ℕ} (ht : 1 ≤ t) (q : Fin m ↪ Fin n)
    (s : Fin m × Fin n →₀ ℕ)
    (hdeg : coordVarDeg (rookGraph q : Set (Fin m × Fin n))ᶜ s = t - 1)
    (hother : ∀ q' : Fin m ↪ Fin n, q' ≠ q →
      t ≤ coordVarDeg (rookGraph q' : Set (Fin m × Fin n))ᶜ s)
    {i j : Fin m} (hij : i ≠ j) :
    s (i, q j) + s (j, q i) + 1 ≤ s (i, q i) + s (j, q j) := by
  classical
  let q' : Fin m ↪ Fin n := (Equiv.swap i j).toEmbedding.trans q
  have hq'ne : q' ≠ q := by
    intro heq
    have h0 := DFunLike.congr_fun heq i
    change q (Equiv.swap i j i) = q i at h0
    rw [Equiv.swap_apply_left] at h0
    exact hij (q.injective h0).symm
  have hq'_ge := hother q' hq'ne
  have hsum_q := coordVarDeg_rookGraph_compl q s
  have hsum_q' := coordVarDeg_rookGraph_compl q' s
  rw [hdeg] at hsum_q
  let R : Finset (Fin m) := (Finset.univ.erase i).erase j
  have hsplit (f : Fin m → ℕ) :
      ∑ x : Fin m, f x = f i + f j + ∑ x ∈ R, f x := by
    have he1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    have he2 := Finset.add_sum_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    rw [← he1, ← he2]
    ring
  have hR_eq : ∑ x ∈ R, s (x, q' x) = ∑ x ∈ R, s (x, q x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
    change s (x, q (Equiv.swap i j x)) = s (x, q x)
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have hq'i : q' i = q j := by
    change q (Equiv.swap i j i) = q j
    rw [Equiv.swap_apply_left]
  have hq'j : q' j = q i := by
    change q (Equiv.swap i j j) = q i
    rw [Equiv.swap_apply_right]
  rw [hsplit (fun x ↦ s (x, q x))] at hsum_q
  rw [hsplit (fun x ↦ s (x, q' x)), hq'i, hq'j, hR_eq] at hsum_q'
  omega

private lemma replace_rook_ineq {m n t : ℕ} (ht : 1 ≤ t) (q : Fin m ↪ Fin n)
    (s : Fin m × Fin n →₀ ℕ)
    (hdeg : coordVarDeg (rookGraph q : Set (Fin m × Fin n))ᶜ s = t - 1)
    (hother : ∀ q' : Fin m ↪ Fin n, q' ≠ q →
      t ≤ coordVarDeg (rookGraph q' : Set (Fin m × Fin n))ᶜ s)
    {k : Fin m} {l : Fin n} (hl : l ∉ Finset.univ.image q) :
    s (k, l) + 1 ≤ s (k, q k) := by
  classical
  have hl_ne (x : Fin m) : q x ≠ l := fun h ↦ hl (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, h⟩)
  let qFun : Fin m → Fin n := Function.update q k l
  have hq_inj : Function.Injective qFun := by
    intro x₁ x₂ heq
    by_cases h1 : x₁ = k <;> by_cases h2 : x₂ = k
    · exact h1.trans h2.symm
    · have : l = q x₂ := by simpa [qFun, h1, h2] using heq
      exact False.elim (hl_ne x₂ this.symm)
    · have : q x₁ = l := by simpa [qFun, h1, h2] using heq
      exact False.elim (hl_ne x₁ this)
    · have : q x₁ = q x₂ := by simpa [qFun, h1, h2] using heq
      exact q.injective this
  let q' : Fin m ↪ Fin n := ⟨qFun, hq_inj⟩
  have hq'ne : q' ≠ q := by
    intro heq
    have h0 := DFunLike.congr_fun heq k
    change Function.update q k l k = q k at h0
    rw [Function.update_self] at h0
    exact hl_ne k h0.symm
  have hq'_ge := hother q' hq'ne
  have hsum_q := coordVarDeg_rookGraph_compl q s
  have hsum_q' := coordVarDeg_rookGraph_compl q' s
  rw [hdeg] at hsum_q
  rw [← Finset.add_sum_erase Finset.univ (fun x ↦ s (x, q x)) (Finset.mem_univ k)] at hsum_q
  rw [← Finset.add_sum_erase Finset.univ (fun x ↦ s (x, q' x)) (Finset.mem_univ k)] at hsum_q'
  have hq'k : q' k = l := Function.update_self k l q
  have hrem_eq : ∑ x ∈ Finset.univ.erase k, s (x, q' x) =
      ∑ x ∈ Finset.univ.erase k, s (x, q x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
    change s (x, Function.update q k l x) = s (x, q x)
    rw [Function.update_of_ne hxk]
  rw [hq'k, hrem_eq] at hsum_q'
  omega

/-- Lower bound on the `v`-number of symbolic powers of `chessboardSRIdeal k m n` for `2 ≤ m ≤ n`
and `2 ≤ t`. -/
theorem lowbound1_chessboardSRIdeal_minimalSymbolicPow {k : Type*} [Field k] {m n t : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) :
    gammaSR m n t ≤ vNumber ((chessboardSRIdeal k m n).minimalSymbolicPow t) := by
  refine le_vNumber_chessboardSRIdeal_minimalSymbolicPow (by omega) hmn (by omega) (by omega)
    fun q s hdeg hother ↦ ?_
  classical
  let S_diag := ∑ i : Fin m, s (i, q i)
  have hsum_s := coordVarDeg_rookGraph_compl q s
  rw [hdeg] at hsum_s
  change t - 1 + S_diag = s.sum fun _ e ↦ e at hsum_s
  let zeros := Finset.univ.filter fun i : Fin m ↦ s (i, q i) = 0
  have hzeros_le : zeros.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
    have hi0 : s (i, q i) = 0 := (Finset.mem_filter.mp hi).2
    have hj0 : s (j, q j) = 0 := (Finset.mem_filter.mp hj).2
    have hineq := swap_rook_ineq (by omega) q s hdeg hother hij
    omega
  have hd_le : dConst m n ≤ S_diag := by
    rw [dConst_def]
    split_ifs with heq
    · have hge : ∑ i ∈ Finset.univ \ zeros, 1 ≤ S_diag := by
        calc
          ∑ _i ∈ Finset.univ \ zeros, 1 ≤ ∑ i ∈ Finset.univ \ zeros, s (i, q i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hnz : s (i, q i) ≠ 0 := fun h ↦
              (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            omega
          _ ≤ S_diag := Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin] at hge
      omega
    · have hlt_mn : m < n := lt_of_le_of_ne hmn heq
      let img := Finset.univ.image q
      let rem := Finset.univ \ img
      have himg_card : img.card = m := by
        rw [Finset.card_image_of_injective _ q.injective, Finset.card_univ, Fintype.card_fin]
      have hrem_pos : rem.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, himg_card]
        omega
      obtain ⟨l, hl⟩ := hrem_pos
      have hl_not : l ∉ img := (Finset.mem_sdiff.mp hl).2
      have hge : m ≤ S_diag := by
        calc
          m = ∑ _k : Fin m, 1 := by simp
          _ ≤ S_diag := Finset.sum_le_sum fun k _ ↦ by
            have hineq := replace_rook_ineq (by omega) q s hdeg hother hl_not (k := k)
            omega
      exact hge
  let P_lt := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2
  have hswap_sum : (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, s (p.1, q p.2)) +
      Nat.choose m 2 ≤ (m - 1) * S_diag := by
    have hsum_lt : ∑ p ∈ P_lt, (s (p.1, q p.2) + s (p.2, q p.1) + 1) ≤
        ∑ p ∈ P_lt, (s (p.1, q p.1) + s (p.2, q p.2)) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      exact swap_rook_ineq (by omega) q s hdeg hother (Finset.mem_filter.mp hp).2.ne
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin,
      sum_lt_swap_eq_offDiag] at hsum_lt
    have h2 := two_mul_sum_lt_eq_sum_offDiag (m := m)
      (g := fun p ↦ s (p.1, q p.1) + s (p.2, q p.2)) (fun i j ↦ Nat.add_comm _ _)
    rw [sum_offDiag_symm_fst (fun i ↦ s (i, q i))] at h2
    have hsum_diag : ∑ p ∈ P_lt, (s (p.1, q p.1) + s (p.2, q p.2)) = (m - 1) * S_diag :=
      Nat.mul_left_cancel (by norm_num) h2
    rw [hsum_diag] at hsum_lt
    exact hsum_lt
  let img := Finset.univ.image q
  let rem := Finset.univ \ img
  have himg_card : img.card = m := by
    rw [Finset.card_image_of_injective _ q.injective, Finset.card_univ, Fintype.card_fin]
  have hrem_card : rem.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      himg_card]
  have hrem_sum : (∑ k : Fin m, ∑ l ∈ rem, s (k, l)) + m * (n - m) ≤ (n - m) * S_diag := by
    have h1 : ∑ k : Fin m, ∑ l ∈ rem, (s (k, l) + 1) ≤
        ∑ k : Fin m, ∑ _l ∈ rem, s (k, q k) := by
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l hl ↦ ?_
      exact replace_rook_ineq (by omega) q s hdeg hother (Finset.mem_sdiff.mp hl).2
    have hLHS : ∑ k : Fin m, ∑ l ∈ rem, (s (k, l) + 1) =
        (∑ k : Fin m, ∑ l ∈ rem, s (k, l)) + m * (n - m) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hrem_card,
        Finset.card_univ, Fintype.card_fin]
    have hRHS : ∑ k : Fin m, ∑ _l ∈ rem, s (k, q k) = (n - m) * S_diag := by
      simp only [Finset.sum_const, smul_eq_mul, hrem_card, ← Finset.mul_sum]
      rfl
    rw [hLHS, hRHS] at h1
    exact h1
  have hdeg_split : t - 1 = (∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, s (p.1, q p.2)) +
      ∑ k : Fin m, ∑ l ∈ rem, s (k, l) := by
    rw [← hdeg, coordVarDeg_rookGraph_compl_eq_sum]
    have hrow (i : Fin m) : ∑ j : Fin n, (if j = q i then 0 else s (i, j)) =
        (∑ k ∈ Finset.univ.erase i, s (i, q k)) + ∑ l ∈ rem, s (i, l) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ img)]
      have hrem_i : ∑ l ∈ rem, (if l = q i then 0 else s (i, l)) = ∑ l ∈ rem, s (i, l) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_ne : l ≠ q i := fun h ↦
          (Finset.mem_sdiff.mp hl).2 (h ▸ Finset.mem_image_of_mem q (Finset.mem_univ i))
        exact ite_eq_right hl_ne
      have himg_i : ∑ j ∈ img, (if j = q i then 0 else s (i, j)) =
          ∑ k ∈ Finset.univ.erase i, s (i, q k) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ q.injective h),
          ← Finset.sum_erase_add Finset.univ (fun k ↦ if q k = q i then 0 else s (i, q k))
            (Finset.mem_univ i), ite_eq_left rfl, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : q k ≠ q i := fun h ↦ (Finset.mem_erase.mp hk).1 (q.injective h)
        exact ite_eq_right hne
      rw [add_comm, himg_i, hrem_i]
    simp_rw [hrow, Finset.sum_add_distrib]
    congr 1
    have hfilt : (Finset.univ : Finset (Fin m)).offDiag =
        Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2 := by
      ext p
      simp [Finset.mem_offDiag]
    rw [hfilt, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_erase_add Finset.univ (fun j ↦ if i ≠ j then s (i, q j) else 0)
      (Finset.mem_univ i), ite_eq_right (not_not.mpr rfl), add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (ite_eq_left (Finset.mem_erase.mp hj).1.symm).symm
  have hcomb : t - 1 + cConst m n ≤ (n - 1) * S_diag := by
    rw [cConst_def, show n - 1 = (m - 1) + (n - m) by omega, add_mul]
    omega
  have hceil_le : (t - 1 + cConst m n) ⌈/⌉ (n - 1) ≤ S_diag :=
    (ceilDiv_le_iff_le_mul (by omega)).mpr hcomb
  rw [gammaSR_def]
  omega

end LowerBound

/-! ### 5. Exact symbolic-power `v`-number for `2 ≤ m ≤ n` and `2 ≤ t` -/

section ExactFormula

private lemma sum_val_fin (m : ℕ) : ∑ i : Fin m, i.val = Nat.choose m 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) m, Finset.sum_range_id, Nat.choose_two_right]

/-- Exact formula for the `v`-number of symbolic powers of `chessboardSRIdeal k m n` when
`2 ≤ m ≤ n` and `2 ≤ t`. -/
theorem vNumber_chessboardSRIdeal_minimalSymbolicPow {k : Type*} [Field k] {m n t : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) :
    vNumber ((chessboardSRIdeal k m n).minimalSymbolicPow t) = gammaSR m n t := by
  refine le_antisymm ?_ (lowbound1_chessboardSRIdeal_minimalSymbolicPow hm hmn ht)
  classical
  let q₀ : Fin m ↪ Fin n := rookEmbedding hmn
  let ρ : ℕ := max (dConst m n) ((t - 1 + cConst m n) ⌈/⌉ (n - 1))
  have hd_le : dConst m n ≤ ρ := le_max_left _ _
  have hceil_le : (t - 1 + cConst m n) ⌈/⌉ (n - 1) ≤ ρ := le_max_right _ _
  have hmul_ge : t - 1 + cConst m n ≤ (n - 1) * ρ :=
    (ceilDiv_le_iff_le_mul (by omega)).mp hceil_le
  have hm1_le : m - 1 ≤ ρ := by
    rw [dConst_def] at hd_le
    split_ifs at hd_le <;> omega
  let α : Fin m → ℕ := fun i ↦ if i.val = 0 then ρ + 1 - m else 1
  have hsum_α : ∑ i : Fin m, α i = ρ := by
    let i₀ : Fin m := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)]
    have hα0 : α i₀ = ρ + 1 - m := by simp [α, i₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, α i = m - 1 := by
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, α i = ∑ _i ∈ Finset.univ.erase i₀, 1 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.val ≠ 0 := fun h ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [α, hne]
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    rw [hα0, hrest]
    omega
  let β : Fin m → Fin n → ℕ := fun i j ↦
    if i.val ≤ j.val ∧ j.val < m then α i else α i - 1
  have hrow_β (i : Fin m) :
      (∑ j ∈ Finset.univ.erase (q₀ i), β i j) + i.val + (n - m) = (n - 1) * α i := by
    have hq₀i : (q₀ i).val = i.val := rfl
    let s1 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < i.val
    let s2 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i.val < j.val ∧ j.val < m
    let s3 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ m ≤ j.val
    have hd12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2.1
      omega
    have hd13 : Disjoint s1 s3 := Finset.disjoint_left.mpr fun j h1 h3 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2
      have h3' := (Finset.mem_filter.mp h3).2
      have := i.isLt
      omega
    have hd23 : Disjoint s2 s3 := Finset.disjoint_left.mpr fun j h2 h3 ↦ by
      have h2' := (Finset.mem_filter.mp h2).2.2
      have h3' := (Finset.mem_filter.mp h3).2
      omega
    have hd123 : Disjoint s1 (s2 ∪ s3) := Finset.disjoint_left.mpr fun j h1 h23 ↦ by
      rcases Finset.mem_union.mp h23 with h2 | h3
      · exact Finset.disjoint_left.mp hd12 h1 h2
      · exact Finset.disjoint_left.mp hd13 h1 h3
    have hunion : Finset.univ.erase (q₀ i) = s1 ∪ (s2 ∪ s3) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        ne_eq, Fin.ext_iff, hq₀i, s1, s2, s3, Finset.mem_filter, true_and]
      omega
    have hcard1 : s1.card = i.val := by
      rw [← Finset.card_range i.val]
      refine Finset.card_bij (fun (j : Fin n) _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro x hx
        exact ⟨⟨x, (Finset.mem_range.mp hx).trans (i.isLt.trans_le hmn)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩
    have hcard3 : s3.card = n - m := by
      rw [← Nat.card_Ico m n]
      refine Finset.card_bij (fun (j : Fin n) _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro x hx
        exact ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hx).1⟩, rfl⟩
    have hcard_tot := congrArg Finset.card hunion
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd23, hcard1, hcard3] at hcard_tot
    have hcard2 : s2.card = m - 1 - i.val := by omega
    have hs1 : ∑ j ∈ s1, β i j = i.val * (α i - 1) := by
      have hcongr : ∑ j ∈ s1, β i j = ∑ _j ∈ s1, (α i - 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
        simp [β, show ¬ (i.val ≤ j.val ∧ j.val < m) by omega]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hcard1]
    have hs2 : ∑ j ∈ s2, β i j = (m - 1 - i.val) * α i := by
      have hcongr : ∑ j ∈ s2, β i j = ∑ _j ∈ s2, α i := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hmem := (Finset.mem_filter.mp hj).2
        simp [β, show i.val ≤ j.val ∧ j.val < m by omega]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hcard2]
    have hs3 : ∑ j ∈ s3, β i j = (n - m) * (α i - 1) := by
      have hcongr : ∑ j ∈ s3, β i j = ∑ _j ∈ s3, (α i - 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hge : m ≤ j.val := (Finset.mem_filter.mp hj).2
        simp [β, show ¬ (i.val ≤ j.val ∧ j.val < m) by omega]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hcard3]
    rw [hunion, Finset.sum_union hd123,
      Finset.sum_union hd23, hs1, hs2, hs3]
    by_cases hα0 : α i = 0
    · have hi0 : i.val = 0 := by
        by_contra hne
        simp [α, hne] at hα0
      have hmn_eq : m = n := by
        by_contra hne
        have hd_m : dConst m n = m := by rw [dConst_def, ite_eq_right hne]
        have hα_pos : 1 ≤ α i := by
          dsimp only [α]
          rw [ite_eq_left hi0]
          omega
        omega
      rw [hα0, hi0, hmn_eq]
      simp
    · have h1 : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr hα0
      have hsub1 : i.val * (α i - 1) + i.val = i.val * α i := by
        calc
          i.val * (α i - 1) + i.val = i.val * ((α i - 1) + 1) := by ring
          _ = i.val * α i := by rw [Nat.sub_add_cancel h1]
      have hsub2 : (n - m) * (α i - 1) + (n - m) = (n - m) * α i := by
        calc
          (n - m) * (α i - 1) + (n - m) = (n - m) * ((α i - 1) + 1) := by ring
          _ = (n - m) * α i := by rw [Nat.sub_add_cancel h1]
      have hmul_sum : i.val + (m - 1 - i.val) + (n - m) = n - 1 := by omega
      calc
        i.val * (α i - 1) + ((m - 1 - i.val) * α i + (n - m) * (α i - 1)) + i.val + (n - m)
            = (i.val * (α i - 1) + i.val) + (m - 1 - i.val) * α i +
                ((n - m) * (α i - 1) + (n - m)) := by ring
        _ = (i.val + (m - 1 - i.val) + (n - m)) * α i := by rw [hsub1, hsub2]; ring
        _ = (n - 1) * α i := by rw [hmul_sum]
  let u : Finset (Fin m × Fin n) := Finset.univ \ rookGraph q₀
  have hsum_u : (∑ x ∈ u, β x.1 x.2) + cConst m n = (n - 1) * ρ := by
    have hu_eq : ∑ x ∈ u, β x.1 x.2 =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase (q₀ i), β i j := by
      have hfilt : u = Finset.univ.filter fun x : Fin m × Fin n ↦ x.2 ≠ q₀ x.1 := by
        ext x
        simp [u, eq_comm]
      rw [hfilt, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_erase_add Finset.univ (fun j ↦ if j ≠ q₀ i then β i j else 0)
        (Finset.mem_univ (q₀ i)), ite_eq_right (not_not.mpr rfl), add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact ite_eq_left (Finset.mem_erase.mp hj).1
    have htot := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ hrow_β i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_fin, sum_val_fin, ← Finset.mul_sum, hsum_α] at htot
    rw [← hu_eq] at htot
    rw [cConst_def]
    omega
  have hK : t - 1 ≤ ∑ x ∈ u, β x.1 x.2 := by omega
  obtain ⟨f, hf_le, hf_sum⟩ := exists_fun_le_sum_eq u (fun x ↦ β x.1 x.2) (t - 1) hK
  let s : Fin m × Fin n →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun x ↦ if x ∈ rookGraph q₀ then α x.1 else f x)
      (fun x _ ↦ Finset.mem_univ x)
  have hs_apply (x : Fin m × Fin n) : s x = if x ∈ rookGraph q₀ then α x.1 else f x := rfl
  have hs_le_β (x : Fin m × Fin n) : s x ≤ β x.1 x.2 := by
    rw [hs_apply]
    split_ifs with hmem
    · have hq := mem_rookGraph_iff.mp hmem
      have hval : x.2.val = x.1.val := by rw [← hq]; rfl
      simp [β, hval, x.1.isLt]
    · exact hf_le x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩)
  have hs_le_α (x : Fin m × Fin n) : s x ≤ α x.1 := by
    have hβα : β x.1 x.2 ≤ α x.1 := by
      dsimp [β]
      split_ifs <;> omega
    exact (hs_le_β x).trans hβα
  have hdeg_q₀ : coordVarDeg (rookGraph q₀ : Set (Fin m × Fin n))ᶜ s = t - 1 := by
    rw [coordVarDeg_eq_sum_fintype]
    have hcongr : (∑ x : Fin m × Fin n,
        if x ∈ (rookGraph q₀ : Set (Fin m × Fin n))ᶜ then s x else 0) =
        ∑ x ∈ u, f x := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun x : Fin m × Fin n ↦
          x ∈ (rookGraph q₀ : Set (Fin m × Fin n))ᶜ) = u := by
        ext x
        simp [u]
      rw [hfilt]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hs_apply, ite_eq_right (Finset.mem_sdiff.mp hx).2]
    rw [hcongr, hf_sum]
  have hsum_q₀ := coordVarDeg_rookGraph_compl q₀ s
  have hdiag_q₀ : ∑ i : Fin m, s (i, q₀ i) = ρ := by
    have hcongr : ∑ i : Fin m, s (i, q₀ i) = ∑ i : Fin m, α i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hs_apply, ite_eq_left (mem_rookGraph_iff.mpr rfl)]
    rw [hcongr, hsum_α]
  rw [hdeg_q₀, hdiag_q₀] at hsum_q₀
  have hother_q : ∀ q : Fin m ↪ Fin n, q ≠ q₀ →
      t ≤ coordVarDeg (rookGraph q : Set (Fin m × Fin n))ᶜ s := by
    intro q hqne
    let diff : Finset (Fin m) := Finset.univ.filter fun i ↦ q i ≠ q₀ i
    have hdiff_ne : diff.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      apply hqne
      refine DFunLike.ext _ _ fun i ↦ ?_
      by_contra hne
      exact Finset.notMem_empty i (hE ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    let i₀ := diff.max' hdiff_ne
    have hi₀_mem : i₀ ∈ diff := Finset.max'_mem diff hdiff_ne
    have hqi₀_ne : q i₀ ≠ q₀ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hgt_eq : ∀ j : Fin m, i₀ < j → q j = q₀ j := by
      intro j hj
      by_contra hne
      have hj_le : j ≤ i₀ := Finset.le_max' diff j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact not_le_of_gt hj hj_le
    have houtside : (q i₀).val < i₀.val ∨ m ≤ (q i₀).val := by
      by_contra! hbetween
      have hne_val : (q i₀).val ≠ i₀.val := fun h ↦
        hqi₀_ne (Fin.ext (by simpa [q₀] using h))
      have hlt_val : i₀.val < (q i₀).val := lt_of_le_of_ne hbetween.1 hne_val.symm
      let j : Fin m := ⟨(q i₀).val, hbetween.2⟩
      have hj_eq : q j = q₀ j := hgt_eq j hlt_val
      have hq₀j : q₀ j = q i₀ := Fin.ext rfl
      exact (lt_irrefl i₀) (hlt_val.trans_eq (congrArg Fin.val (q.injective (hj_eq.trans hq₀j))))
    have hαi₀_pos : 1 ≤ α i₀ := by
      by_cases hi₀0 : i₀.val = 0
      · have hm_lt_n : m < n := by
          rcases houtside with hlt | hge
          · omega
          · exact lt_of_le_of_lt hge (q i₀).isLt
        have hmn_ne : m ≠ n := hm_lt_n.ne
        have hd_m : dConst m n = m := by rw [dConst_def, ite_eq_right hmn_ne]
        dsimp only [α]
        rw [ite_eq_left hi₀0]
        omega
      · simp [α, hi₀0]
    have hs_i₀ : s (i₀, q i₀) + 1 ≤ α i₀ := by
      have hle_β : s (i₀, q i₀) ≤ β i₀ (q i₀) := hs_le_β (i₀, q i₀)
      have hβ_eq : β i₀ (q i₀) = α i₀ - 1 := by
        dsimp [β]
        rw [ite_eq_right]
        omega
      omega
    have hsum_diag_le : (∑ i : Fin m, s (i, q i)) + 1 ≤ ρ := by
      rw [← hsum_α, ← Finset.add_sum_erase Finset.univ (fun i ↦ s (i, q i)) (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, s (i, q i) ≤
          ∑ i ∈ Finset.univ.erase i₀, α i :=
        Finset.sum_le_sum fun i _ ↦ hs_le_α (i, q i)
      omega
    have hsum_q := coordVarDeg_rookGraph_compl q s
    omega
  have hv_le := vNumber_chessboardSRIdeal_minimalSymbolicPow_le (k := k) (by omega) hmn (by omega)
    (by omega) q₀ s hdeg_q₀ hother_q
  rw [← hsum_q₀] at hv_le
  rw [gammaSR_def]
  exact hv_le

/-- Unified `v`-number formula for symbolic powers `(chessboardSRIdeal k m n).minimalSymbolicPow t`
across all parameters `1 ≤ m ≤ n` and `2 ≤ t`. -/
theorem vNumber_chessboardSRIdeal_minimalSymbolicPow_of_one_le {k : Type*} [Field k] {m n t : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) :
    vNumber ((chessboardSRIdeal k m n).minimalSymbolicPow t) =
      if m = 1 ∧ n = 1 then 0
      else if m = 1 then t + (t - 1) ⌈/⌉ (n - 1)
      else gammaSR m n t := by
  by_cases hm1 : m = 1
  · subst hm1
    by_cases hn1 : n = 1
    · subst hn1; simp [vNumber_chessboardSRIdeal_one_one_minimalSymbolicPow (by omega : 1 ≤ t)]
    · simp [hn1,
        vNumber_chessboardSRIdeal_one_minimalSymbolicPow (by omega : 2 ≤ n) (by omega : 1 ≤ t)]
  · simp [hm1, vNumber_chessboardSRIdeal_minimalSymbolicPow (by omega) hmn ht]

end ExactFormula

end Papers.arxiv_2609_37112
end
