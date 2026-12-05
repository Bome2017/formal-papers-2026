module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2608_24262.Defs
public import Papers.arxiv_2608_24262.NormalForms

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Foundations for Theorem 4.1 (Locally Finite Semirings)

This module provides the first half of the proof of Theorem 4.1 (`thm:eq-iff-loc-fin`) of
Olle Torstensson, *Weighted Alternating Tree Automata* (`arXiv:2608.24262`, Section 4):

## Main definitions

- `sqWATA`: the 1-state WATA over `monadicAlphabet` and any commutative semiring `K` recognizing
  `γ^n α ↦ x^(2^n)`.
- `mulAlphabet`, `mulTree`, `mulWATA`: the 4-symbol string alphabet `{u^(1), v^(1), #^(1), α^(0)}`
  and 4-state WATA over any commutative semiring `K` recognizing `u^i # v^j α ↦ x^(i * j)`.

## Main results

- `locallyFinite_recAlt_subset_rec`: if `K` is locally finite, then `Rec_alt(S, K) ⊆ Rec(S, K)`
  (the `←` direction of Theorem 4.1).
- `exists_pow_injective_of_not_isLocallyFinite`: every non-locally-finite commutative semiring
  contains an element whose natural-number powers are pairwise distinct.
- `positive_hankel_det`: positive Hankel determinant identity `det^+(A * B) = det^-(A * B)` over
  an arbitrary commutative semiring `K`.
- `wta_monadic_hankel_det`, `wta_mul_hankel_det`: Hankel determinant identities for WTAs on
  `monadicAlphabet` and `mulAlphabet`.
- `not_rec_sqWATA_two_of_natCast_injective`: Case 1 of Kostolányi–Mišún (2018, Theorem 7.1),
  when `Nat.cast : ℕ → K` is injective.
-/

public section

namespace Papers.arxiv_2608_24262

universe u v q

/-! ### `←` direction of Theorem 4.1: Locally finite semirings satisfy `Rec_alt(K) ⊆ Rec(K)` -/

/-- Theorem 4.1 (`thm:eq-iff-loc-fin`), `←` direction: if `K` is locally finite, every
WATA-recognizable weighted tree language over `K` is WTA-recognizable. -/
theorem locallyFinite_recAlt_subset_rec {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (hLF : IsLocallyFinite K) {L : Tree S → K} (hL : IsRecAlt S L) :
    IsRec S L := by
  classical
  cases subsingleton_or_nontrivial K with
  | inl hsub =>
    let B : WTA S Unit K := { designated := ∅, rules := fun _ _ ↦ ∅, wt := fun _ _ _ ↦ 0 }
    have hlang : B.lang = L := by
      funext t
      exact Subsingleton.elim _ _
    rw [← hlang]
    exact B.isRec_lang
  | inr hnt =>
    rw [isRecAlt_iff] at hL
    rcases hL with ⟨Q₀, hF₀, hN₀, A₀, rfl⟩
    rcases exists_initialNormalized_wata A₀ with ⟨Q, hF, hN, A, hinit, hlangA⟩
    rw [WATA.isInitialNormalized_iff] at hinit
    rcases hinit with ⟨Q_d, hAinit⟩
    rw [← hlangA]
    -- Collect all coefficients appearing in `A.delta` and take the generated subsemiring `KSub`.
    let coeffSet : Set K :=
      ⋃ (q : Q) (σ : S.Symbol),
        Set.range (fun m : (A.delta q σ).support ↦ (A.delta q σ).coeff m.1)
    have hcoeff_fin : coeffSet.Finite :=
      Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_range _
    have hsub_fin : (Subsemiring.closure coeffSet : Set K).Finite :=
      (isLocallyFinite_iff K).mp hLF coeffSet hcoeff_fin
    let KSub := Subsemiring.closure coeffSet
    let : Fintype KSub := hsub_fin.fintype
    have hcoeff_mem : ∀ (q : Q) (σ : S.Symbol) (m : Q × Fin (S.rank σ) →₀ ℕ),
        (A.delta q σ).coeff m ∈ KSub := by
      intro q σ m
      by_cases hm : m ∈ (A.delta q σ).support
      · refine Subsemiring.subset_closure ?_
        simp only [coeffSet, Set.mem_iUnion, Set.mem_range]
        exact ⟨q, σ, ⟨m, hm⟩, rfl⟩
      · have h0 : (A.delta q σ).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
        rw [h0]
        exact KSub.zero_mem
    -- Lift `A.delta q σ` to `MvPolynomial (Q × Fin (S.rank σ)) KSub`.
    let deltaSub : (q : Q) → (σ : S.Symbol) → MvPolynomial (Q × Fin (S.rank σ)) KSub :=
      fun q σ ↦
        ∑ m ∈ (A.delta q σ).support,
          MvPolynomial.monomial m ⟨(A.delta q σ).coeff m, hcoeff_mem q σ m⟩
    have hdeltaSub_map : ∀ (q : Q) (σ : S.Symbol),
        MvPolynomial.map KSub.subtype (deltaSub q σ) = A.delta q σ := by
      intro q σ
      dsimp only [deltaSub]
      rw [map_sum]
      conv_rhs => rw [(A.delta q σ).as_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.map_monomial]
      rfl
    have heval_mem : ∀ (t : Tree S) (q : Q), A.evalState q t ∈ KSub := by
      intro t
      induction t with
      | node σ ts ih =>
        intro q
        rw [WATA.evalState_node, ← hdeltaSub_map q σ, MvPolynomial.eval_map]
        let fSub : Q × Fin (S.rank σ) → KSub := fun p ↦ ⟨A.evalState p.1 (ts p.2), ih p.2 p.1⟩
        have hheval : MvPolynomial.eval₂ KSub.subtype
            (fun p ↦ KSub.subtype (fSub p)) (deltaSub q σ) =
            KSub.subtype (MvPolynomial.eval fSub (deltaSub q σ)) := by
          simpa using (MvPolynomial.hom_eval₂ (deltaSub q σ) (RingHom.id KSub)
            KSub.subtype fSub).symm
        change MvPolynomial.eval₂ KSub.subtype (fun p ↦ KSub.subtype (fSub p)) (deltaSub q σ) ∈ KSub
        rw [hheval]
        exact (MvPolynomial.eval fSub (deltaSub q σ)).2
    let evalSub : Tree S → Q → KSub := fun t q ↦ ⟨A.evalState q t, heval_mem t q⟩
    have hevalSub_node : ∀ (q : Q) (σ : S.Symbol) (ts : Fin (S.rank σ) → Tree S),
        evalSub (.node σ ts) q =
          MvPolynomial.eval (fun p : Q × Fin (S.rank σ) ↦ evalSub (ts p.2) p.1)
            (deltaSub q σ) := by
      intro q σ ts
      apply Subtype.ext
      change A.evalState q (.node σ ts) =
        KSub.subtype (MvPolynomial.eval (fun p ↦ evalSub (ts p.2) p.1) (deltaSub q σ))
      rw [WATA.evalState_node, ← hdeltaSub_map q σ, MvPolynomial.eval_map]
      simpa using (MvPolynomial.hom_eval₂ (deltaSub q σ) (RingHom.id KSub)
        KSub.subtype (fun p ↦ evalSub (ts p.2) p.1)).symm
    -- Monomial polynomial functions `KSub^Q → KSub` form a finite nonempty state space `MonFun`.
    let MonFun := { f : (Q → KSub) → KSub //
      ∃ e : Q →₀ ℕ, f = fun v ↦ ∏ q : Q, (v q) ^ (e q) }
    have : Finite MonFun := Subtype.finite
    let : Fintype MonFun := Fintype.ofFinite MonFun
    let ofExp : (Q →₀ ℕ) → MonFun := fun e ↦ ⟨fun v ↦ ∏ q : Q, (v q) ^ (e q), ⟨e, rfl⟩⟩
    have : Nonempty MonFun := ⟨ofExp 0⟩
    let canon : MonFun → (Q →₀ ℕ) := fun mf ↦ mf.2.choose
    have hcanon : ∀ (mf : MonFun) (v : Q → KSub),
        mf.1 v = ∏ q : Q, (v q) ^ (canon mf q) :=
      fun mf v ↦ congrFun mf.2.choose_spec v
    let projVar : Q → MonFun := fun q ↦ ofExp (Finsupp.single q 1)
    have hprojVar_eval : ∀ (q : Q) (v : Q → KSub), (projVar q).1 v = v q := by
      intro q v
      change (∏ r : Q, (v r) ^ ((Finsupp.single q 1) r)) = v q
      rw [Finset.prod_eq_single q]
      · simp
      · intro r _ hr
        simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ q) h
    have hprojVar_inj : Function.Injective projVar := by
      intro q₁ q₂ h
      by_contra hne
      let v : Q → KSub := fun r ↦ if r = q₁ then 1 else 0
      have hv := congrFun (congrArg Subtype.val h) v
      rw [hprojVar_eval, hprojVar_eval] at hv
      have h01 : (1 : K) = (0 : K) := by
        have hv' := congrArg Subtype.val hv
        simp [v, Ne.symm hne] at hv'
      exact zero_ne_one h01.symm
    -- For each `mf : MonFun` and `σ : S.Symbol`, form
    -- `P(mf, σ) = ∏ q, deltaSub(q, σ)^(canon mf q)`.
    let P : MonFun → (σ : S.Symbol) → MvPolynomial (Q × Fin (S.rank σ)) KSub :=
      fun mf σ ↦ ∏ q : Q, (deltaSub q σ) ^ (canon mf q)
    let childTuple : (σ : S.Symbol) → (Q × Fin (S.rank σ) →₀ ℕ) →
        (Fin (S.rank σ) → MonFun) :=
      fun σ m i ↦ ofExp (Finsupp.equivFunOnFinite.symm (fun q ↦ m (q, i)))
    have hchildTuple_eval : ∀ (σ : S.Symbol) (m : Q × Fin (S.rank σ) →₀ ℕ)
        (i : Fin (S.rank σ)) (v : Q → KSub),
        (childTuple σ m i).1 v = ∏ q : Q, (v q) ^ (m (q, i)) := by
      intro σ m i v
      rfl
    let B : WTA S MonFun K :=
      { designated := Q_d.image projVar
        rules := fun mf σ ↦ (P mf σ).support.image (childTuple σ)
        wt := fun mf σ qs ↦
          KSub.subtype
            (∑ m ∈ (P mf σ).support.filter (fun m ↦ childTuple σ m = qs), (P mf σ).coeff m) }
    have hstate : ∀ (t : Tree S) (mf : MonFun),
        B.evalState mf t = KSub.subtype (mf.1 (evalSub t)) := by
      intro t
      induction t with
      | node σ ts ih =>
        intro mf
        rw [WTA.evalState_node]
        change ∑ qs ∈ (P mf σ).support.image (childTuple σ),
          KSub.subtype
            (∑ m ∈ (P mf σ).support.filter (fun m ↦ childTuple σ m = qs), (P mf σ).coeff m) *
            ∏ i : Fin (S.rank σ), B.evalState (qs i) (ts i) = _
        have hsub_prod : ∀ qs : Fin (S.rank σ) → MonFun,
            (∏ i : Fin (S.rank σ), B.evalState (qs i) (ts i)) =
              KSub.subtype (∏ i : Fin (S.rank σ), (qs i).1 (evalSub (ts i))) := by
          intro qs
          rw [map_prod]
          exact Finset.prod_congr rfl fun i _ ↦ ih i (qs i)
        simp only [hsub_prod, ← map_mul, ← map_sum]
        congr 1
        have hfiber :
            (∑ qs ∈ (P mf σ).support.image (childTuple σ),
              (∑ m ∈ (P mf σ).support.filter (fun m ↦ childTuple σ m = qs), (P mf σ).coeff m) *
                ∏ i : Fin (S.rank σ), (qs i).1 (evalSub (ts i))) =
            ∑ m ∈ (P mf σ).support,
              (P mf σ).coeff m * ∏ i : Fin (S.rank σ), (childTuple σ m i).1 (evalSub (ts i)) := by
          have h1 : ∀ qs ∈ (P mf σ).support.image (childTuple σ),
              (∑ m ∈ (P mf σ).support.filter (fun m ↦ childTuple σ m = qs), (P mf σ).coeff m) *
                (∏ i : Fin (S.rank σ), (qs i).1 (evalSub (ts i))) =
              ∑ m ∈ (P mf σ).support.filter (fun m ↦ childTuple σ m = qs),
                (P mf σ).coeff m *
                  ∏ i : Fin (S.rank σ), (childTuple σ m i).1 (evalSub (ts i)) := by
            intro qs _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [(Finset.mem_filter.mp hm).2]
          rw [Finset.sum_congr rfl h1]
          exact Finset.sum_fiberwise_of_maps_to
            (fun m hm ↦ Finset.mem_image_of_mem (childTuple σ) hm) _
        rw [hfiber]
        have hterm : ∀ m ∈ (P mf σ).support,
            (P mf σ).coeff m * ∏ i : Fin (S.rank σ), (childTuple σ m i).1 (evalSub (ts i)) =
            (P mf σ).coeff m *
              ∏ p : Q × Fin (S.rank σ), (evalSub (ts p.2) p.1) ^ (m p) := by
          intro m _
          congr 1
          simp only [hchildTuple_eval]
          rw [Fintype.prod_prod_type_right]
        rw [Finset.sum_congr rfl hterm, ← MvPolynomial.eval_eq']
        dsimp only [P]
        rw [map_prod, hcanon mf]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [map_pow, hevalSub_node]
    have hlang : B.lang = A.lang := by
      funext t
      rw [WTA.lang_eq, WATA.lang_eq, hAinit, map_sum]
      change ∑ mf ∈ Q_d.image projVar, B.evalState mf t =
        ∑ q ∈ Q_d, MvPolynomial.eval (fun r ↦ A.evalState r t) (MvPolynomial.X q)
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hprojVar_inj h)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hstate t (projVar q), hprojVar_eval, MvPolynomial.eval_X]
      rfl
    rw [← hlang]
    exact B.isRec_lang

/-! ### Dichotomy: non-locally-finite semirings have an infinite-order element -/

/-- Every non-locally-finite commutative semiring `K` contains an element `a : K` whose powers
`n ↦ a ^ n` are all distinct. -/
theorem exists_pow_injective_of_not_isLocallyFinite {K : Type v} [CommSemiring K]
    (hnotLF : ¬ IsLocallyFinite K) :
    ∃ a : K, Function.Injective (fun n : ℕ ↦ a ^ n) := by
  classical
  by_contra hall
  push Not at hall
  apply hnotLF
  rw [isLocallyFinite_iff]
  intro s hs
  -- First show `Set.range (Nat.cast : ℕ → K)` is finite using `hall 2`.
  have hnat_fin : (Set.range (Nat.cast : ℕ → K)).Finite := by
    have h2 := hall (2 : K)
    unfold Function.Injective at h2
    push Not at h2
    rcases h2 with ⟨i, j, hij, hne⟩
    have hlt : ∃ a b : ℕ, a < b ∧ ((2 ^ a : ℕ) : K) = ((2 ^ b : ℕ) : K) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, by simpa using hij⟩
      · exact ⟨j, i, h, by simpa using hij.symm⟩
    rcases hlt with ⟨a, b, hab, hpow⟩
    let p : ℕ := 2 ^ a
    let d : ℕ := 2 ^ b - 2 ^ a
    have hlt_pow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide : 1 < 2) hab
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt_pow
    have hpd_nat : p + d = 2 ^ b := Nat.add_sub_of_le (le_of_lt hlt_pow)
    have hpd : ((p + d : ℕ) : K) = (p : K) := by
      rw [hpd_nat]
      exact hpow.symm
    have hperiod : ∀ n : ℕ, p ≤ n → ((n + d : ℕ) : K) = (n : K) := by
      intro n hn
      have hdecomp : n = p + (n - p) := (Nat.add_sub_of_le hn).symm
      rw [hdecomp, Nat.add_right_comm, Nat.cast_add, hpd, ← Nat.cast_add]
    have hreduce : ∀ n : ℕ, ∃ r < p + d, (n : K) = (r : K) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hsmall : n < p + d
        · exact ⟨n, hsmall, rfl⟩
        · have hge_pd : p + d ≤ n := Nat.le_of_not_lt hsmall
          have hge : p ≤ n - d := Nat.le_sub_of_add_le hge_pd
          have hd_le : d ≤ n := le_trans (Nat.le_add_left d p) hge_pd
          have hlt' : n - d < n := Nat.sub_lt (lt_of_lt_of_le hd_pos hd_le) hd_pos
          rcases ih (n - d) hlt' with ⟨r, hr, hreq⟩
          refine ⟨r, hr, ?_⟩
          have heq : (n - d) + d = n := Nat.sub_add_cancel hd_le
          rw [← heq, hperiod (n - d) hge, hreq]
    have hsub : Set.range (Nat.cast : ℕ → K) ⊆ Set.range (fun r : Fin (p + d) ↦ (r.1 : K)) := by
      rintro _ ⟨n, rfl⟩
      rcases hreduce n with ⟨r, hr, hreq⟩
      exact ⟨⟨r, hr⟩, hreq.symm⟩
    exact (Set.finite_range _).subset hsub
  -- Every element `a : K` has a finite set of powers `{a ^ n | n : ℕ}`.
  have hpow_fin : ∀ a : K, (Set.range (fun n : ℕ ↦ a ^ n)).Finite := by
    intro a
    have ha := hall a
    unfold Function.Injective at ha
    push Not at ha
    rcases ha with ⟨i, j, hij, hne⟩
    have hlt : ∃ p q : ℕ, p < q ∧ a ^ p = a ^ q := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, hij.symm⟩
    rcases hlt with ⟨p, q, hpq, hpow⟩
    let d : ℕ := q - p
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hpq
    have hstep : ∀ n : ℕ, p ≤ n → a ^ (n + d) = a ^ n := by
      intro n hn
      have hdecomp : n = p + (n - p) := (Nat.add_sub_of_le hn).symm
      have hpd : p + d = q := Nat.add_sub_of_le (le_of_lt hpq)
      rw [hdecomp, Nat.add_right_comm, pow_add, hpd, ← hpow, ← pow_add]
    have hreduce : ∀ n : ℕ, ∃ r < p + d, a ^ n = a ^ r := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hsmall : n < p + d
        · exact ⟨n, hsmall, rfl⟩
        · have hge : p ≤ n - d := by omega
          have hlt' : n - d < n := by omega
          rcases ih (n - d) hlt' with ⟨r, hr, hreq⟩
          refine ⟨r, hr, ?_⟩
          have heq : (n - d) + d = n := Nat.sub_add_cancel (by omega)
          rw [← heq, hstep (n - d) hge, hreq]
    have hsub : Set.range (fun n : ℕ ↦ a ^ n) ⊆ Set.range (fun r : Fin (p + d) ↦ a ^ r.1) := by
      rintro _ ⟨n, rfl⟩
      rcases hreduce n with ⟨r, hr, hreq⟩
      exact ⟨⟨r, hr⟩, hreq.symm⟩
    exact (Set.finite_range _).subset hsub
  -- Every finite set `s` generates a finite submonoid `M`.
  let : Fintype s := hs.fintype
  have hmon_fin : ∀ t : Finset K, (Submonoid.closure (t : Set K) : Set K).Finite := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.coe_empty, Submonoid.closure_empty, Submonoid.coe_bot]
      exact Set.finite_singleton 1
    | insert a t _ ih =>
      let Mset : Set K :=
        Set.image2 (· * ·) (Set.range (fun n : ℕ ↦ a ^ n)) (Submonoid.closure (t : Set K) : Set K)
      have hM_fin : Mset.Finite := (hpow_fin a).image2 (· * ·) ih
      let M : Submonoid K :=
        { carrier := Mset
          one_mem' := ⟨1, ⟨0, pow_zero a⟩, 1, (Submonoid.closure _).one_mem, mul_one 1⟩
          mul_mem' := by
            rintro _ _ ⟨_, ⟨m, rfl⟩, y₁, hy₁, rfl⟩ ⟨_, ⟨n, rfl⟩, y₂, hy₂, rfl⟩
            refine ⟨a ^ (m + n), ⟨m + n, rfl⟩, y₁ * y₂, (Submonoid.closure _).mul_mem hy₁ hy₂, ?_⟩
            rw [pow_add]
            ac_rfl }
      have hsub : Submonoid.closure (insert a (t : Set K)) ≤ M := by
        rw [Submonoid.closure_le]
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hxa | hxt
        · rw [hxa]
          exact ⟨a ^ 1, ⟨1, rfl⟩, 1, (Submonoid.closure _).one_mem, by simp⟩
        · exact ⟨a ^ 0, ⟨0, rfl⟩, x, Submonoid.subset_closure hxt, by simp⟩
      rw [Finset.coe_insert]
      exact hM_fin.subset hsub
  have hM_fin : (Submonoid.closure s : Set K).Finite := by
    have hs_eq : (hs.toFinset : Set K) = s := hs.coe_toFinset
    rw [← hs_eq]
    exact hmon_fin hs.toFinset
  -- Finite linear combinations of `Submonoid.closure s` with coefficients in `range Nat.cast`
  -- form a finite subsemiring containing `s`.
  let MFin : Finset K := hM_fin.toFinset
  let NFin : Finset K := hnat_fin.toFinset
  let Sset : Set K := Set.range (fun c : MFin → NFin ↦ ∑ m : MFin, (c m).1 * m.1)
  have hS_fin : Sset.Finite := Set.finite_range _
  have hmem_Sset_sum : ∀ f : MFin → ℕ, (∑ m : MFin, (f m : K) * m.1) ∈ Sset := by
    intro f
    refine ⟨fun m ↦ ⟨(f m : K), hnat_fin.mem_toFinset.mpr ⟨f m, rfl⟩⟩, rfl⟩
  let Ssub : Subsemiring K :=
    { carrier := Sset
      zero_mem' := by
        simpa using hmem_Sset_sum (fun _ ↦ 0)
      one_mem' := by
        have h1 : (1 : K) ∈ MFin := hM_fin.mem_toFinset.mpr (Submonoid.closure s).one_mem
        have hsum : (∑ m : MFin, ((if m = ⟨1, h1⟩ then 1 else 0 : ℕ) : K) * m.1) = 1 := by
          rw [Finset.sum_eq_single ⟨1, h1⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hsum]
        exact hmem_Sset_sum _
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        have hc₁ : ∀ m : MFin, ∃ n : ℕ, (c₁ m).1 = (n : K) := fun m ↦ by
          have := hnat_fin.mem_toFinset.mp (c₁ m).2
          rcases this with ⟨n, hn⟩
          exact ⟨n, hn.symm⟩
        have hc₂ : ∀ m : MFin, ∃ n : ℕ, (c₂ m).1 = (n : K) := fun m ↦ by
          have := hnat_fin.mem_toFinset.mp (c₂ m).2
          rcases this with ⟨n, hn⟩
          exact ⟨n, hn.symm⟩
        choose f₁ hf₁ using hc₁
        choose f₂ hf₂ using hc₂
        have heq : (∑ m : MFin, (c₁ m).1 * m.1) + (∑ m : MFin, (c₂ m).1 * m.1) =
            ∑ m : MFin, ((f₁ m + f₂ m : ℕ) : K) * m.1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hf₁ m, hf₂ m, Nat.cast_add, add_mul]
        rw [heq]
        exact hmem_Sset_sum (fun m ↦ f₁ m + f₂ m)
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        have hc₁ : ∀ m : MFin, ∃ n : ℕ, (c₁ m).1 = (n : K) := fun m ↦ by
          rcases hnat_fin.mem_toFinset.mp (c₁ m).2 with ⟨n, hn⟩
          exact ⟨n, hn.symm⟩
        have hc₂ : ∀ m : MFin, ∃ n : ℕ, (c₂ m).1 = (n : K) := fun m ↦ by
          rcases hnat_fin.mem_toFinset.mp (c₂ m).2 with ⟨n, hn⟩
          exact ⟨n, hn.symm⟩
        choose f₁ hf₁ using hc₁
        choose f₂ hf₂ using hc₂
        let prodM : MFin → MFin → MFin := fun m₁ m₂ ↦
          ⟨m₁.1 * m₂.1, hM_fin.mem_toFinset.mpr
            ((Submonoid.closure s).mul_mem (hM_fin.mem_toFinset.mp m₁.2)
              (hM_fin.mem_toFinset.mp m₂.2))⟩
        let g : MFin → ℕ := fun m ↦
          ∑ p ∈ (Finset.univ : Finset (MFin × MFin)).filter (fun p ↦ prodM p.1 p.2 = m),
            f₁ p.1 * f₂ p.2
        have heq : (∑ m₁ : MFin, (c₁ m₁).1 * m₁.1) * (∑ m₂ : MFin, (c₂ m₂).1 * m₂.1) =
            ∑ m : MFin, (g m : K) * m.1 := by
          rw [Finset.sum_mul_sum]
          have hpair :
              (∑ m₁ : MFin, ∑ m₂ : MFin, (c₁ m₁).1 * m₁.1 * ((c₂ m₂).1 * m₂.1)) =
              ∑ p : MFin × MFin, ((f₁ p.1 * f₂ p.2 : ℕ) : K) * (prodM p.1 p.2).1 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
            rw [hf₁ m₁, hf₂ m₂, Nat.cast_mul]
            change ((f₁ m₁ : K) * m₁.1) * ((f₂ m₂ : K) * m₂.1) =
              ((f₁ m₁ : K) * (f₂ m₂ : K)) * (m₁.1 * m₂.1)
            ac_rfl
          rw [hpair]
          symm
          have hfib : (∑ m : MFin, (g m : K) * m.1) =
              ∑ m : MFin,
                ∑ p ∈ (Finset.univ : Finset (MFin × MFin)).filter (fun p ↦ prodM p.1 p.2 = m),
                  ((f₁ p.1 * f₂ p.2 : ℕ) : K) * (prodM p.1 p.2).1 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp only [g]
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [(Finset.mem_filter.mp hp).2]
          rw [hfib]
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [heq]
        exact hmem_Sset_sum g }
  have hsub : Subsemiring.closure s ≤ Ssub := by
    rw [Subsemiring.closure_le]
    intro x hx
    have hxM : x ∈ MFin := hM_fin.mem_toFinset.mpr (Submonoid.subset_closure hx)
    have hsum : (∑ m : MFin, ((if m = ⟨x, hxM⟩ then 1 else 0 : ℕ) : K) * m.1) = x := by
      rw [Finset.sum_eq_single ⟨x, hxM⟩]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hsum]
    exact hmem_Sset_sum _
  exact hS_fin.subset hsub

/-! ### Positive Hankel determinant over arbitrary commutative semirings -/

/-- Positive Hankel determinant identity: for any commutative semiring `K` and matrices
`A : (k+1) × k`, `B : k × (k+1)` over `K`, the even and odd parts of the determinant of `A * B`
are equal in `K`. -/
theorem positive_hankel_det {K : Type v} [CommSemiring K] {k : ℕ}
    (A : Matrix (Fin (k + 1)) (Fin k) K) (B : Matrix (Fin k) (Fin (k + 1)) K) :
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
        (fun σ ↦ Equiv.Perm.sign σ = 1), ∏ i : Fin (k + 1), (A * B) i (σ i)) =
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
        (fun σ ↦ Equiv.Perm.sign σ = -1), ∏ i : Fin (k + 1), (A * B) i (σ i)) := by
  classical
  let Var := (Fin (k + 1) × Fin k) ⊕ (Fin k × Fin (k + 1))
  let A_N : Matrix (Fin (k + 1)) (Fin k) (MvPolynomial Var ℕ) :=
    fun i r ↦ MvPolynomial.X (.inl (i, r))
  let B_N : Matrix (Fin k) (Fin (k + 1)) (MvPolynomial Var ℕ) :=
    fun r j ↦ MvPolynomial.X (.inr (r, j))
  let H_N : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial Var ℕ) := A_N * B_N
  let ιZ : ℕ →+* ℤ := Nat.castRingHom ℤ
  let mapZ : MvPolynomial Var ℕ →+* MvPolynomial Var ℤ := MvPolynomial.map ιZ
  let A_Z : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial Var ℤ) :=
    fun i r ↦ if hr : r.1 < k then MvPolynomial.X (.inl (i, ⟨r.1, hr⟩)) else 0
  let B_Z : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial Var ℤ) :=
    fun r j ↦ if hr : r.1 < k then MvPolynomial.X (.inr (⟨r.1, hr⟩, j)) else 0
  have hAZ_det : A_Z.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last k) fun i ↦ by
      simp [A_Z]
  have hHZ_eq : ∀ i j : Fin (k + 1), (A_Z * B_Z) i j = mapZ (H_N i j) := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast : A_Z i (Fin.last k) * B_Z (Fin.last k) j = 0 := by
      simp [A_Z]
    rw [hlast, add_zero]
    dsimp only [H_N, mapZ]
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [A_Z, B_Z, A_N, B_N]
  have hdet0 : (A_Z * B_Z).transpose.det = 0 := by
    rw [Matrix.det_transpose, Matrix.det_mul, hAZ_det, zero_mul]
  let Spos : Finset (Equiv.Perm (Fin (k + 1))) :=
    Finset.univ.filter (fun σ ↦ Equiv.Perm.sign σ = 1)
  let Sneg : Finset (Equiv.Perm (Fin (k + 1))) :=
    Finset.univ.filter (fun σ ↦ Equiv.Perm.sign σ = -1)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    have h12 : (1 : ℤˣ) = -1 := e1.symm.trans e2
    exact absurd (congrArg Units.val h12) (by decide)
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Spos, Sneg]
    exact Int.units_eq_one_or (Equiv.Perm.sign σ)
  have hdet_split :
      (∑ σ ∈ Spos, ∏ i : Fin (k + 1), (A_Z * B_Z) i (σ i)) =
      (∑ σ ∈ Sneg, ∏ i : Fin (k + 1), (A_Z * B_Z) i (σ i)) := by
    rw [Matrix.det_apply] at hdet0
    rw [← hunion, Finset.sum_union hdisj] at hdet0
    have hpos_sum :
        (∑ σ ∈ Spos, Equiv.Perm.sign σ • ∏ i : Fin (k + 1), (A_Z * B_Z).transpose (σ i) i) =
        ∑ σ ∈ Spos, ∏ i : Fin (k + 1), (A_Z * B_Z) i (σ i) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2, one_smul]
      rfl
    have hneg_sum :
        (∑ σ ∈ Sneg, Equiv.Perm.sign σ • ∏ i : Fin (k + 1), (A_Z * B_Z).transpose (σ i) i) =
        - ∑ σ ∈ Sneg, ∏ i : Fin (k + 1), (A_Z * B_Z) i (σ i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2, Units.neg_smul, one_smul]
      rfl
    rw [hpos_sum, hneg_sum, ← sub_eq_add_neg] at hdet0
    exact sub_eq_zero.mp hdet0
  have hpoly_nat :
      (∑ σ ∈ Spos, ∏ i : Fin (k + 1), H_N i (σ i)) =
      (∑ σ ∈ Sneg, ∏ i : Fin (k + 1), H_N i (σ i)) := by
    apply MvPolynomial.map_injective ιZ Nat.cast_injective
    change mapZ _ = mapZ _
    simp only [map_sum, map_prod]
    simpa only [← hHZ_eq] using hdet_split
  let evalK : MvPolynomial Var ℕ →+* K :=
    MvPolynomial.eval₂Hom (Nat.castRingHom K) (fun v ↦
      match v with
      | .inl (i, r) => A i r
      | .inr (r, j) => B r j)
  have hevalK_H : ∀ i j : Fin (k + 1), evalK (H_N i j) = (A * B) i j := by
    intro i j
    dsimp only [H_N]
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      simp [A_N, B_N, evalK]
  have hres := congrArg evalK hpoly_nat
  simp only [map_sum, map_prod, hevalK_H] at hres
  exact hres

/-! ### Standard test languages (`x^(2^n)` and `x^(i*j)`) and WTA Hankel identities -/

/-- The 1-state WATA over `monadicAlphabet` and an arbitrary commutative semiring `K`
recognizing `γ^n α ↦ x^(2^n)`. -/
noncomputable def sqWATA {K : Type v} [CommSemiring K] (x : K) :
    WATA monadicAlphabet.{u} Unit K where
  init := MvPolynomial.X ()
  delta _ σ :=
    match σ with
    | ⟨false⟩ => MvPolynomial.C x
    | ⟨true⟩ => MvPolynomial.X ((), ⟨0, Nat.zero_lt_one⟩) ^ 2

/-- Evaluation of `sqWATA x`: `L(γ^n α) = x^(2^n)`. -/
theorem sqWATA_lang {K : Type v} [CommSemiring K] (x : K) (n : ℕ) :
    (sqWATA.{u} x).lang (monadicTree n) = x ^ (2 ^ n) := by
  have hdelta_alpha : (sqWATA.{u} x).delta () monadicAlpha = MvPolynomial.C x := rfl
  have hdelta_gamma : (sqWATA.{u} x).delta () monadicGamma =
      MvPolynomial.X ((), ⟨0, Nat.zero_lt_one⟩) ^ 2 := rfl
  have hstate : ∀ m : ℕ, (sqWATA.{u} x).evalState () (monadicTree m) = x ^ (2 ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [monadicTree_zero, WATA.evalState_node, hdelta_alpha]
      simp
    | succ m ih =>
      rw [monadicTree_succ, WATA.evalState_node, hdelta_gamma, map_pow, MvPolynomial.eval_X, ih,
        ← pow_mul, pow_succ, mul_comm]
  rw [WATA.lang_eq]
  have hinit : (sqWATA.{u} x).init = MvPolynomial.X () := rfl
  rw [hinit, MvPolynomial.eval_X, hstate n]

/-- Transition matrix of a WTA for a unary symbol `γ`. -/
noncomputable def wtaUnaryMatrix {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (B : WTA S Q K) (γ : S.Symbol) (hγ : S.rank γ = 1) :
    Matrix Q Q K :=
  fun p q ↦ by
    classical
    exact ∑ qs ∈ B.rules p γ,
      if qs ⟨0, by rw [hγ]; omega⟩ = q then B.wt p γ qs else 0

/-- Iterating a unary symbol `γ` on a tree multiplies the WTA state vector by `wtaUnaryMatrix`. -/
theorem wta_evalState_unary_iter {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {K : Type v} [CommSemiring K] (B : WTA S Q K) (γ : S.Symbol) (hγ : S.rank γ = 1)
    (t₀ : Tree S) :
    ∀ (n : ℕ) (p : Q),
      B.evalState p (Nat.iterate (fun t ↦ .node γ (fun _ ↦ t)) n t₀) =
        ∑ q : Q, ((wtaUnaryMatrix B γ hγ) ^ n) p q * B.evalState q t₀ := by
  classical
  intro n
  induction n with
  | zero =>
    intro p
    simp [Matrix.one_apply]
  | succ n ih =>
    intro p
    rw [Function.iterate_succ_apply', WTA.evalState_node]
    have hprod_one : ∀ qs : Fin (S.rank γ) → Q,
        (∏ i : Fin (S.rank γ),
          B.evalState (qs i) (Nat.iterate (fun t ↦ .node γ (fun _ ↦ t)) n t₀)) =
        B.evalState (qs ⟨0, by rw [hγ]; omega⟩)
          (Nat.iterate (fun t ↦ .node γ (fun _ ↦ t)) n t₀) := by
      intro qs
      rw [Finset.prod_eq_single ⟨0, by rw [hγ]; omega⟩]
      · intro i _ hi
        exfalso
        exact hi (Fin.ext (by have := i.2; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hprod_one]
    have hstep :
        (∑ qs ∈ B.rules p γ,
          B.wt p γ qs * B.evalState (qs ⟨0, by rw [hγ]; omega⟩)
            (Nat.iterate (fun t ↦ .node γ (fun _ ↦ t)) n t₀)) =
        ∑ r : Q, wtaUnaryMatrix B γ hγ p r *
          B.evalState r (Nat.iterate (fun t ↦ .node γ (fun _ ↦ t)) n t₀) := by
      dsimp only [wtaUnaryMatrix]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun qs _ ↦ ?_
      simp
    rw [hstep]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc]

/-- Hankel determinant identity for a `k`-state WTA on `monadicAlphabet`. -/
theorem wta_monadic_hankel_det {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (B : WTA monadicAlphabet.{u} Q K)
    (uSeq vSeq : Fin (Fintype.card Q + 1) → ℕ) :
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (Fintype.card Q + 1)))).filter
        (fun σ ↦ Equiv.Perm.sign σ = 1),
        ∏ i : Fin (Fintype.card Q + 1), B.lang (monadicTree (uSeq i + vSeq (σ i)))) =
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (Fintype.card Q + 1)))).filter
        (fun σ ↦ Equiv.Perm.sign σ = -1),
        ∏ i : Fin (Fintype.card Q + 1), B.lang (monadicTree (uSeq i + vSeq (σ i)))) := by
  classical
  let k := Fintype.card Q
  let eQ : Q ≃ Fin k := Fintype.equivFin Q
  let M : Matrix Q Q K := wtaUnaryMatrix B monadicGamma rfl
  let Amat : Matrix (Fin (k + 1)) (Fin k) K :=
    fun i r ↦ ∑ p ∈ B.designated, (M ^ (uSeq i)) p (eQ.symm r)
  let Bmat : Matrix (Fin k) (Fin (k + 1)) K :=
    fun r j ↦ B.evalState (eQ.symm r) (monadicTree (vSeq j))
  have hiter : ∀ (a b : ℕ),
      Nat.iterate (fun t : Tree monadicAlphabet.{u} ↦ .node monadicGamma (fun _ ↦ t))
        a (monadicTree b) = monadicTree (a + b) := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Function.iterate_succ_apply', ih, Nat.succ_add, monadicTree_succ]
  have hAB : ∀ i j : Fin (k + 1),
      (Amat * Bmat) i j = B.lang (monadicTree (uSeq i + vSeq j)) := by
    intro i j
    rw [WTA.lang_eq, Matrix.mul_apply]
    have hsum_Q :
        (∑ r : Fin k, Amat i r * Bmat r j) =
        ∑ q : Q, (∑ p ∈ B.designated, (M ^ (uSeq i)) p q) *
          B.evalState q (monadicTree (vSeq j)) := by
      refine Fintype.sum_equiv eQ.symm _ _ fun r ↦ rfl
    rw [hsum_Q]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hiter (uSeq i) (vSeq j)]
    exact (wta_evalState_unary_iter B monadicGamma rfl (monadicTree (vSeq j)) (uSeq i) p).symm
  simpa only [hAB] using positive_hankel_det Amat Bmat

/-- The 4-symbol string alphabet `{u^(1), v^(1), #^(1), α^(0)}` used to construct the
multiplication language `u^i # v^j α ↦ x^(i * j)` over any commutative semiring `K`.
Encoding: `0 ↦ α^(0)`, `1 ↦ u^(1)`, `2 ↦ v^(1)`, `3 ↦ #^(1)`. -/
abbrev mulAlphabet : RankedAlphabet.{u} where
  Symbol := ULift.{u} (Fin 4)
  fintype := inferInstance
  rank s := match s.down with | ⟨0, _⟩ => 0 | _ => 1
  exists_rank_zero := ⟨ULift.up 0, rfl⟩

/-- Nullary symbol `α^(0)` of `mulAlphabet`. -/
abbrev mulAlpha : mulAlphabet.{u}.Symbol := ULift.up 0

/-- Unary symbol `u^(1)` of `mulAlphabet`. -/
abbrev mulU : mulAlphabet.{u}.Symbol := ULift.up 1

/-- Unary symbol `v^(1)` of `mulAlphabet`. -/
abbrev mulV : mulAlphabet.{u}.Symbol := ULift.up 2

/-- Unary symbol `#^(1)` of `mulAlphabet`. -/
abbrev mulHash : mulAlphabet.{u}.Symbol := ULift.up 3

/-- The suffix tree `v^j α` over `mulAlphabet`. -/
def mulVTree : ℕ → Tree mulAlphabet.{u}
  | 0 => .node mulAlpha Fin.elim0
  | j + 1 => .node mulV (fun _ ↦ mulVTree j)

/-- The tree `u^i # v^j α` over `mulAlphabet`. -/
def mulTree : ℕ → ℕ → Tree mulAlphabet.{u}
  | 0, j => .node mulHash (fun _ ↦ mulVTree j)
  | i + 1, j => .node mulU (fun _ ↦ mulTree i j)

/-- Recursive equation for `mulTree`. -/
theorem mulTree_succ (i j : ℕ) :
    mulTree.{u} (i + 1) j = .node mulU (fun _ ↦ mulTree.{u} i j) := by
  rfl

/-- The 4-state WATA over `mulAlphabet` and an arbitrary commutative semiring `K` recognizing
`u^i # v^j α ↦ x^(i * j)`.
States: `0 = q_0` (evaluates to `1` on `v^j α`), `1 = q_v` (`x^j` on `v^j α`),
`2 = q_#` (`x^j` on `u^i # v^j α`), `3 = q_1` (`x^(i * j)` on `u^i # v^j α`). -/
noncomputable def mulWATA {K : Type v} [CommSemiring K] (x : K) :
    WATA mulAlphabet.{u} (Fin 4) K where
  init := MvPolynomial.X 3
  delta q σ :=
    match q, σ with
    | 0, ⟨0⟩ => 1
    | 0, ⟨2⟩ => MvPolynomial.X (0, ⟨0, Nat.zero_lt_one⟩)
    | 1, ⟨0⟩ => 1
    | 1, ⟨2⟩ => MvPolynomial.C x * MvPolynomial.X (1, ⟨0, Nat.zero_lt_one⟩)
    | 2, ⟨3⟩ => MvPolynomial.X (1, ⟨0, Nat.zero_lt_one⟩)
    | 2, ⟨1⟩ => MvPolynomial.X (2, ⟨0, Nat.zero_lt_one⟩)
    | 3, ⟨3⟩ => MvPolynomial.X (0, ⟨0, Nat.zero_lt_one⟩)
    | 3, ⟨1⟩ =>
      MvPolynomial.X (3, ⟨0, Nat.zero_lt_one⟩) * MvPolynomial.X (2, ⟨0, Nat.zero_lt_one⟩)
    | _, _ => 0

/-- Evaluation of `mulWATA x`: `L(u^i # v^j α) = x^(i * j)`. -/
theorem mulWATA_lang {K : Type v} [CommSemiring K] (x : K) (i j : ℕ) :
    (mulWATA.{u} x).lang (mulTree i j) = x ^ (i * j) := by
  have hd00 : (mulWATA.{u} x).delta 0 mulAlpha = 1 := rfl
  have hd10 : (mulWATA.{u} x).delta 1 mulAlpha = 1 := rfl
  have hd02 : (mulWATA.{u} x).delta 0 mulV = MvPolynomial.X (0, ⟨0, Nat.zero_lt_one⟩) := rfl
  have hd12 : (mulWATA.{u} x).delta 1 mulV =
      MvPolynomial.C x * MvPolynomial.X (1, ⟨0, Nat.zero_lt_one⟩) := rfl
  have hd23 : (mulWATA.{u} x).delta 2 mulHash = MvPolynomial.X (1, ⟨0, Nat.zero_lt_one⟩) := rfl
  have hd33 : (mulWATA.{u} x).delta 3 mulHash = MvPolynomial.X (0, ⟨0, Nat.zero_lt_one⟩) := rfl
  have hd21 : (mulWATA.{u} x).delta 2 mulU = MvPolynomial.X (2, ⟨0, Nat.zero_lt_one⟩) := rfl
  have hd31 : (mulWATA.{u} x).delta 3 mulU =
      MvPolynomial.X (3, ⟨0, Nat.zero_lt_one⟩) * MvPolynomial.X (2, ⟨0, Nat.zero_lt_one⟩) := rfl
  have hv : ∀ m : ℕ,
      (mulWATA.{u} x).evalState 0 (mulVTree m) = 1 ∧
      (mulWATA.{u} x).evalState 1 (mulVTree m) = x ^ m := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [mulVTree, WATA.evalState_node, hd00]; simp
      · rw [mulVTree, WATA.evalState_node, hd10]; simp
    | succ m ih =>
      constructor
      · rw [mulVTree, WATA.evalState_node, hd02, MvPolynomial.eval_X, ih.1]
      · rw [mulVTree, WATA.evalState_node, hd12, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, ih.2, pow_succ']
  have hu : ∀ m : ℕ,
      (mulWATA.{u} x).evalState 2 (mulTree m j) = x ^ j ∧
      (mulWATA.{u} x).evalState 3 (mulTree m j) = x ^ (m * j) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [mulTree, WATA.evalState_node, hd23, MvPolynomial.eval_X, (hv j).2]
      · rw [mulTree, WATA.evalState_node, hd33, MvPolynomial.eval_X, (hv j).1, zero_mul, pow_zero]
    | succ m ih =>
      constructor
      · rw [mulTree, WATA.evalState_node, hd21, MvPolynomial.eval_X, ih.1]
      · rw [mulTree, WATA.evalState_node, hd31, map_mul, MvPolynomial.eval_X,
          MvPolynomial.eval_X, ih.2, ih.1, ← pow_add, Nat.add_mul, one_mul]
  rw [WATA.lang_eq]
  have hinit : (mulWATA.{u} x).init = MvPolynomial.X 3 := rfl
  rw [hinit, MvPolynomial.eval_X, (hu i).2]

/-- Pushing `mulWATA x` along a semiring homomorphism `φ : K →+* R` yields `mulWATA (φ x)`. -/
theorem ringHom_comp_mulWATA_lang {K : Type v} {R : Type v} [CommSemiring K] [CommSemiring R]
    (φ : K →+* R) (x : K) :
    φ ∘ (mulWATA.{u} x).lang = (mulWATA.{u} (φ x)).lang := by
  have hst : ∀ (t : Tree mulAlphabet.{u}) (q' : Fin 4),
      φ ((mulWATA.{u} x).evalState q' t) = (mulWATA.{u} (φ x)).evalState q' t := by
    intro t
    induction t with
    | node σ ts ih =>
      intro q'
      rcases σ with ⟨⟨s, hs⟩⟩
      rw [WATA.evalState_node, WATA.evalState_node]
      match q', s with
      | ⟨0, _⟩, 0 => change φ (MvPolynomial.eval _ 1) = MvPolynomial.eval _ 1; simp
      | ⟨1, _⟩, 0 => change φ (MvPolynomial.eval _ 1) = MvPolynomial.eval _ 1; simp
      | ⟨0, _⟩, 2 =>
        change φ (MvPolynomial.eval _ (MvPolynomial.X (0, 0))) =
          MvPolynomial.eval _ (MvPolynomial.X (0, 0))
        simp [ih]
      | ⟨1, _⟩, 2 =>
        change φ (MvPolynomial.eval _ (MvPolynomial.C x * MvPolynomial.X (1, 0))) =
          MvPolynomial.eval _ (MvPolynomial.C (φ x) * MvPolynomial.X (1, 0))
        simp [ih]
      | ⟨2, _⟩, 3 =>
        change φ (MvPolynomial.eval _ (MvPolynomial.X (1, 0))) =
          MvPolynomial.eval _ (MvPolynomial.X (1, 0))
        simp [ih]
      | ⟨3, _⟩, 3 =>
        change φ (MvPolynomial.eval _ (MvPolynomial.X (0, 0))) =
          MvPolynomial.eval _ (MvPolynomial.X (0, 0))
        simp [ih]
      | ⟨2, _⟩, 1 =>
        change φ (MvPolynomial.eval _ (MvPolynomial.X (2, 0))) =
          MvPolynomial.eval _ (MvPolynomial.X (2, 0))
        simp [ih]
      | ⟨3, _⟩, 1 =>
        change φ (MvPolynomial.eval _ (MvPolynomial.X (3, 0) * MvPolynomial.X (2, 0))) =
          MvPolynomial.eval _ (MvPolynomial.X (3, 0) * MvPolynomial.X (2, 0))
        simp [ih]
      | ⟨0, _⟩, 1 | ⟨0, _⟩, 3 | ⟨1, _⟩, 1 | ⟨1, _⟩, 3
      | ⟨2, _⟩, 0 | ⟨2, _⟩, 2 | ⟨3, _⟩, 0 | ⟨3, _⟩, 2 =>
        change φ (MvPolynomial.eval _ 0) = MvPolynomial.eval _ 0; simp
      | ⟨_ + 4, hq⟩, _ => omega
      | _, _ + 4 => omega
  funext t
  rw [Function.comp_apply, WATA.lang_eq, WATA.lang_eq]
  change φ (MvPolynomial.eval _ (MvPolynomial.X 3)) = MvPolynomial.eval _ (MvPolynomial.X 3)
  simp only [MvPolynomial.eval_X, hst t 3]

/-- Hankel determinant identity for a `k`-state WTA on `mulAlphabet`. -/
theorem wta_mul_hankel_det {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (B : WTA mulAlphabet.{u} Q K)
    (uSeq vSeq : Fin (Fintype.card Q + 1) → ℕ) :
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (Fintype.card Q + 1)))).filter
        (fun σ ↦ Equiv.Perm.sign σ = 1),
        ∏ i : Fin (Fintype.card Q + 1), B.lang (mulTree (uSeq i) (vSeq (σ i)))) =
    (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (Fintype.card Q + 1)))).filter
        (fun σ ↦ Equiv.Perm.sign σ = -1),
        ∏ i : Fin (Fintype.card Q + 1), B.lang (mulTree (uSeq i) (vSeq (σ i)))) := by
  classical
  let k := Fintype.card Q
  let eQ : Q ≃ Fin k := Fintype.equivFin Q
  let M : Matrix Q Q K := wtaUnaryMatrix B mulU rfl
  let Amat : Matrix (Fin (k + 1)) (Fin k) K :=
    fun i r ↦ ∑ p ∈ B.designated, (M ^ (uSeq i)) p (eQ.symm r)
  let Bmat : Matrix (Fin k) (Fin (k + 1)) K :=
    fun r j ↦ B.evalState (eQ.symm r) (mulTree 0 (vSeq j))
  have hiter : ∀ (a b : ℕ),
      Nat.iterate (fun t : Tree mulAlphabet.{u} ↦ .node mulU (fun _ ↦ t))
        a (mulTree 0 b) = mulTree a b := by
    intro a b
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  have hAB : ∀ i j : Fin (k + 1),
      (Amat * Bmat) i j = B.lang (mulTree (uSeq i) (vSeq j)) := by
    intro i j
    rw [WTA.lang_eq, Matrix.mul_apply]
    have hsum_Q :
        (∑ r : Fin k, Amat i r * Bmat r j) =
        ∑ q : Q, (∑ p ∈ B.designated, (M ^ (uSeq i)) p q) *
          B.evalState q (mulTree 0 (vSeq j)) := by
      refine Fintype.sum_equiv eQ.symm _ _ fun r ↦ rfl
    rw [hsum_Q]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hiter (uSeq i) (vSeq j)]
    exact (wta_evalState_unary_iter B mulU rfl (mulTree 0 (vSeq j)) (uSeq i) p).symm
  simpa only [hAB] using positive_hankel_det Amat Bmat

/-! ### Case 1 of Kostolányi–Mišún (2018, Theorem 7.1): injective `Nat.cast : ℕ → K` -/

/-- When `Nat.cast : ℕ → K` is injective, the language `γ^n α ↦ (2^(2^n) : K)` is not
recognized by any WTA over `K`. -/
theorem not_rec_sqWATA_two_of_natCast_injective {K : Type v} [CommSemiring K]
    (hinj : Function.Injective (Nat.cast : ℕ → K)) :
    ¬ IsRec monadicAlphabet.{u} (sqWATA.{u} (2 : K)).lang := by
  classical
  rw [isRec_iff]
  rintro ⟨Q, hF, hN, B, hlang⟩
  let k := Fintype.card Q
  let n : ℕ := (k + 1).factorial
  let uSeq : Fin (k + 1) → ℕ := fun i ↦ n + i.1
  let vSeq : Fin (k + 1) → ℕ := fun j ↦ j.1
  have hdet := wta_monadic_hankel_det B uSeq vSeq
  have hval : ∀ i j : Fin (k + 1),
      B.lang (monadicTree (uSeq i + vSeq j)) = ((2 ^ (2 ^ (n + i.1 + j.1)) : ℕ) : K) := by
    intro i j
    rw [hlang, sqWATA_lang]
    push_cast
    rfl
  simp only [hval, ← Nat.cast_prod, ← Nat.cast_sum] at hdet
  have hnat :
      (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
          (fun σ ↦ Equiv.Perm.sign σ = 1),
          ∏ i : Fin (k + 1), 2 ^ (2 ^ (n + i.1 + (σ i).1))) =
      (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
          (fun σ ↦ Equiv.Perm.sign σ = -1),
          ∏ i : Fin (k + 1), 2 ^ (2 ^ (n + i.1 + (σ i).1))) :=
    hinj hdet
  let F : Equiv.Perm (Fin (k + 1)) → ℕ := fun σ ↦ ∑ i : Fin (k + 1), 2 ^ (i.1 + (σ i).1)
  have hprod_eq : ∀ σ : Equiv.Perm (Fin (k + 1)),
      (∏ i : Fin (k + 1), 2 ^ (2 ^ (n + i.1 + (σ i).1))) = 2 ^ (2 ^ n * F σ) := by
    intro σ
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_add]
    congr 1
    omega
  -- For any `σ ≠ 1`, `F σ < F 1` via `2 * F 1 - 2 * F σ = ∑ i, (2^i - 2^(σ i))^2 > 0`.
  have hF_lt : ∀ σ : Equiv.Perm (Fin (k + 1)), σ ≠ 1 → F σ < F 1 := by
    intro σ hne
    have hdiff : (2 : ℤ) * (F 1 : ℤ) - 2 * (F σ : ℤ) =
        ∑ i : Fin (k + 1), ((2 ^ i.1 : ℤ) - (2 ^ (σ i).1 : ℤ)) ^ 2 := by
      have hsq : ∀ i : Fin (k + 1),
          ((2 ^ i.1 : ℤ) - (2 ^ (σ i).1 : ℤ)) ^ 2 =
            ((2 ^ (i.1 + i.1) : ℕ) : ℤ) + ((2 ^ ((σ i).1 + (σ i).1) : ℕ) : ℤ) -
              2 * ((2 ^ (i.1 + (σ i).1) : ℕ) : ℤ) := by
        intro i
        push_cast [pow_add]
        have h1 : ((2 : ℤ) ^ i.1 - 2 ^ (σ i).1) ^ 2 =
            (2 : ℤ) ^ i.1 * 2 ^ i.1 + 2 ^ (σ i).1 * 2 ^ (σ i).1 -
              2 * (2 ^ i.1 * 2 ^ (σ i).1) := by
          rw [sq, sub_mul, mul_sub, mul_sub]
          have hc : (2 : ℤ) ^ (σ i).1 * 2 ^ i.1 = 2 ^ i.1 * 2 ^ (σ i).1 := mul_comm _ _
          rw [hc]
          omega
        exact h1
      simp_rw [hsq]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hperm : (∑ i : Fin (k + 1), ((2 ^ ((σ i).1 + (σ i).1) : ℕ) : ℤ)) =
          ∑ i : Fin (k + 1), ((2 ^ (i.1 + i.1) : ℕ) : ℤ) :=
        Equiv.sum_comp σ (fun j : Fin (k + 1) ↦ ((2 ^ (j.1 + j.1) : ℕ) : ℤ))
      rw [hperm]
      have hF1 : (F 1 : ℤ) = ∑ i : Fin (k + 1), ((2 ^ (i.1 + i.1) : ℕ) : ℤ) := by
        simp [F]
      have hFσ : (F σ : ℤ) = ∑ i : Fin (k + 1), ((2 ^ (i.1 + (σ i).1) : ℕ) : ℤ) := by
        simp [F]
      rw [← hF1, ← hFσ]
      omega
    have hex : ∃ i : Fin (k + 1), σ i ≠ i := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hpow_ne : (2 ^ i₀.1 : ℤ) ≠ (2 ^ (σ i₀).1 : ℤ) := by
      intro heq
      have hnat_eq : 2 ^ i₀.1 = 2 ^ (σ i₀).1 := by exact_mod_cast heq
      have hval_eq : i₀.1 = (σ i₀).1 :=
        Nat.pow_right_injective (by decide : 2 ≤ 2) hnat_eq
      exact hi₀ (Fin.ext hval_eq.symm)
    have hterm_pos : (0 : ℤ) < ((2 ^ i₀.1 : ℤ) - (2 ^ (σ i₀).1 : ℤ)) ^ 2 := by
      have hsub_ne : (2 ^ i₀.1 : ℤ) - (2 ^ (σ i₀).1 : ℤ) ≠ 0 := sub_ne_zero.mpr hpow_ne
      exact sq_pos_of_ne_zero hsub_ne
    have hsum_pos : (0 : ℤ) < ∑ i : Fin (k + 1), ((2 ^ i.1 : ℤ) - (2 ^ (σ i).1 : ℤ)) ^ 2 := by
      refine lt_of_lt_of_le hterm_pos ?_
      exact Finset.single_le_sum
        (f := fun i : Fin (k + 1) ↦ ((2 ^ i.1 : ℤ) - (2 ^ (σ i).1 : ℤ)) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    omega
  have hF1_pos : 1 ≤ F 1 := by
    have h0 : 1 ≤ 2 ^ ((0 : Fin (k + 1)).1 + (0 : Fin (k + 1)).1) := by simp
    refine le_trans h0 ?_
    exact Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ 2 ^ (i.1 + i.1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  have heven_ge : 2 ^ (2 ^ n * F 1) ≤
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
          (fun σ ↦ Equiv.Perm.sign σ = 1),
          ∏ i : Fin (k + 1), 2 ^ (2 ^ (n + i.1 + (σ i).1)) := by
    rw [← hprod_eq 1]
    exact Finset.single_le_sum
      (f := fun σ : Equiv.Perm (Fin (k + 1)) ↦
        ∏ i : Fin (k + 1), 2 ^ (2 ^ (n + i.1 + (σ i).1)))
      (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Equiv.Perm.sign_one⟩)
  have hodd_lt :
      (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
          (fun σ ↦ Equiv.Perm.sign σ = -1),
          ∏ i : Fin (k + 1), 2 ^ (2 ^ (n + i.1 + (σ i).1))) <
      2 ^ (2 ^ n * F 1) := by
    have hterm_le : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
        (fun σ ↦ Equiv.Perm.sign σ = -1),
        (∏ i : Fin (k + 1), 2 ^ (2 ^ (n + i.1 + (σ i).1))) ≤
          2 ^ (2 ^ n * (F 1 - 1)) := by
      intro σ hσ
      rw [hprod_eq σ]
      have hne1 : σ ≠ 1 := by
        intro h1
        have hsign := (Finset.mem_filter.mp hσ).2
        rw [h1, Equiv.Perm.sign_one] at hsign
        exact absurd (congrArg Units.val hsign) (by decide)
      have hlt := hF_lt σ hne1
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ (by omega))
    have hcard_le : ((Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
        (fun σ ↦ Equiv.Perm.sign σ = -1)).card ≤ n := by
      calc _ ≤ Fintype.card (Equiv.Perm (Fin (k + 1))) := Finset.card_le_univ _
        _ = (k + 1).factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    have hn_lt : n < 2 ^ (2 ^ n) :=
      lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self
    calc (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
            (fun σ ↦ Equiv.Perm.sign σ = -1),
            ∏ i : Fin (k + 1), 2 ^ (2 ^ (n + i.1 + (σ i).1)))
        ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
            (fun σ ↦ Equiv.Perm.sign σ = -1), 2 ^ (2 ^ n * (F 1 - 1)) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter
            (fun σ ↦ Equiv.Perm.sign σ = -1)).card * 2 ^ (2 ^ n * (F 1 - 1)) := by simp
      _ ≤ n * 2 ^ (2 ^ n * (F 1 - 1)) := Nat.mul_le_mul_right _ hcard_le
      _ < 2 ^ (2 ^ n) * 2 ^ (2 ^ n * (F 1 - 1)) :=
          Nat.mul_lt_mul_of_pos_right hn_lt (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ (2 ^ n * F 1) := by
          rw [← pow_add]
          congr 1
          calc 2 ^ n + 2 ^ n * (F 1 - 1) = 2 ^ n * 1 + 2 ^ n * (F 1 - 1) := by rw [mul_one]
            _ = 2 ^ n * (1 + (F 1 - 1)) := (Nat.mul_add _ _ _).symm
            _ = 2 ^ n * F 1 := by congr 1; omega
  exact not_lt_of_ge (hnat ▸ heven_ge) hodd_lt

end Papers.arxiv_2608_24262
