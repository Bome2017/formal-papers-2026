module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan P. Aguilera, Nick Bezhanishvili, Tenyo
   Takahashi, "The Cardinalities of Intervals of Equational Theories and Logics",
   arXiv:2603.27203v2, https://arxiv.org/abs/2603.27203v2, DOI:
   https://doi.org/10.1017/s1755020326101269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27203.EquationalCoding

/-!
# Gödel-Coded Equational Theory Intervals and Bounded Term-Validity Checkers

Formalizes the effective $\Pi^0_1$ interval bound (Lemma 3.1) and
table-parameterized primitive-recursive term-validity checkers used for countable-language
equational theory intervals in Aguilera, Bezhanishvili, and Takahashi (*The Cardinalities of
Intervals of Equational Theories and Logics*, `arXiv:2603.27203v2`):

- `mem_codedEqSetInterval_iff` and `mem_codedEqInterval_iff`: syntactic characterization of coded
  equational-theory intervals in Cantor space `ℕ → Bool`.
- `setInterval_isPi0In_one` and `interval_isPi0In_one`: $\Pi^0_1$ definability of `[T₀, T₁]` over
  effectively presented countable signatures.
- `sigArityPrefixReal`, `isTermCodeWithTable`, `primrec_isTermCodeWithTable`, and
  `validTermCode_iff_withTable`: prefix-table term-validity checking for general countable
  signatures (supporting `VarietyIntervals`).
-/

public section

open FirstOrder FirstOrder.Language Cardinal CategoryTheory

namespace Papers.arxiv_2603_27203

universe u v

section GodelCoding

variable {L : FirstOrder.Language.{u, v}}

/-! ### Lemma 3.1: Effective Gödel-Coded Interval Characterization -/

lemma mem_le_encode_list : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ Encodable.encode l
  | [], _, h => nomatch h
  | hd :: tl, _, h => by
    change _ ≤ (Nat.pair (Encodable.encode hd) (Encodable.encode tl)).succ
    rw [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact le_trans (Nat.left_le_pair _ _) (Nat.le_succ _)
    · exact le_trans (mem_le_encode_list hmem)
        (le_trans (Nat.right_le_pair _ _) (Nat.le_succ _))

private lemma isRepTermBound_of_le (eSig : Encodable (Σ k, L.Functions k)) (sC s'C : ℕ) :
    ∀ {n : ℕ} (t : L.Term (Fin n)) (t'C fuel : ℕ),
      encodeTerm eSig t + 1 ≤ fuel →
      isRepTermBound sC s'C fuel (encodeTerm eSig t) t'C = true →
      isRepTermCode sC s'C (encodeTerm eSig t) t'C = true
  | _, .var i, t'C, 0, hle, _ => by omega
  | _, .var i, t'C, f + 1, _, h => by
    rw [isRepTermCode_def]
    simp only [isRepTermBound_succ, encodeTerm_var, Nat.unpair_pair, Bool.and_eq_true,
      beq_iff_eq] at h ⊢
    split_ifs at h with hbase hhead
    · simp [hbase]
    · simp at hhead
  | _, @Term.func _ _ k f ts, t'C, 0, hle, _ => by omega
  | _, @Term.func _ _ k f ts, t'C, fuel + 1, hle, h => by
    rw [isRepTermCode_def]
    simp only [isRepTermBound_succ, Bool.and_eq_true, beq_iff_eq] at h ⊢
    split_ifs at h ⊢ with hbase hhead hlen
    · rfl
    · simp only [encodeTerm_func, Nat.unpair_pair, Option.getD_some, Encodable.encodek,
        List.length_ofFn, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        List.all_eq_true] at h ⊢
      obtain ⟨i₀, hi₀, hrec, hrest⟩ := h
      simp only [List.getD, List.getElem?_ofFn, hi₀, dite_eq_left, Option.getD_some] at hrec
      have hsub_le : encodeTerm eSig (ts ⟨i₀, hi₀⟩) + 1 ≤
          encodeTerm eSig (Term.func f ts) := by
        have hmem : encodeTerm eSig (ts ⟨i₀, hi₀⟩) ∈
            List.ofFn fun i ↦ encodeTerm eSig (ts i) :=
          List.mem_ofFn.mpr ⟨⟨i₀, hi₀⟩, rfl⟩
        have h1 : encodeTerm eSig (ts ⟨i₀, hi₀⟩) ≤
            Encodable.encode (List.ofFn fun i ↦ encodeTerm eSig (ts i)) :=
          mem_le_encode_list hmem
        rw [encodeTerm_func]
        simp only [Nat.pair]
        split_ifs <;> nlinarith
      have hrec' := isRepTermBound_of_le eSig sC s'C (ts ⟨i₀, hi₀⟩) _ fuel
        (le_trans hsub_le (Nat.le_of_succ_le_succ hle)) hrec
      refine ⟨i₀, hi₀, ?_, hrest⟩
      simp only [List.getD, List.getElem?_ofFn, hi₀, dite_eq_left, Option.getD_some]
      rw [isRepTermCode_def] at hrec'
      exact isRepTermBound_mono hsub_le hrec'

/-- Characterization of the coded interval `codedEqSetInterval eSig Φ₀ Φ₁` in Cantor space
`ℕ → Bool` in terms of the seven conditions of Lemma 3.1. -/
theorem mem_codedEqSetInterval_iff (eSig : Encodable (Σ k, L.Functions k))
    (Φ₀ Φ₁ : Set L.FinEquation) (x : ℕ → Bool) :
    x ∈ codedEqSetInterval eSig Φ₀ Φ₁ ↔
      (∀ k : ℕ, x k = true → ValidEqCode eSig k) ∧
      (∀ k : ℕ, ValidTermCode eSig k → x (reflEqCode k) = true) ∧
      (∀ k : ℕ, x k = true → x (symmEqCode k) = true) ∧
      (∀ p : ℕ, (x p.unpair.1 = true ∧ x p.unpair.2 = true ∧ transMatchCode p) →
        x (transEqCode p) = true) ∧
      (∀ p : ℕ,
        let eqC := p.unpair.1
        let tC := p.unpair.2.unpair.1
        let t'C := p.unpair.2.unpair.2
        let n := eqC.unpair.1
        let sC := eqC.unpair.2.unpair.1
        let s'C := eqC.unpair.2.unpair.2
        (x eqC = true ∧ ValidTermCode eSig (Nat.pair n tC) ∧
          ValidTermCode eSig (Nat.pair n t'C) ∧ isRepTermCode sC s'C tC t'C = true) →
          x (Nat.pair n (Nat.pair tC t'C)) = true) ∧
      (∀ p : ℕ,
        let eqC := p.unpair.1
        let m := p.unpair.2.unpair.1
        let sigmaEnc := p.unpair.2.unpair.2
        let n := eqC.unpair.1
        let sC := eqC.unpair.2.unpair.1
        let s'C := eqC.unpair.2.unpair.2
        let sigmaList := (Encodable.decode (α := List ℕ) sigmaEnc).getD []
        (x eqC = true ∧ Encodable.encode sigmaList = sigmaEnc ∧ sigmaList.length = n ∧
          ∀ i < n, ValidTermCode eSig (Nat.pair m (sigmaList.getD i 0))) →
          x (Nat.pair m
            (Nat.pair (substTermCode sigmaEnc sC) (substTermCode sigmaEnc s'C))) = true) ∧
      (∀ k : ℕ, (encodeEqSet eSig Φ₀ k = true → x k = true) ∧
        (x k = true → encodeEqSet eSig Φ₁ k = true)) := by
  constructor
  · rintro ⟨T, ⟨hΦ₀, hΦ₁⟩, rfl⟩
    have hTh : ∀ e : L.FinEquation, EqThClosure (T : Set L.FinEquation) e → e ∈ T := fun e he ↦ by
      rw [← EqTheory.closure_coe T]
      exact (eqThClosure_iff_mem_closure (T : Set L.FinEquation) e).mp he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨e, _, rfl⟩ := (encodeEqSet_eq_true_iff eSig (T : Set L.FinEquation) k).mp hk
      exact ⟨e, rfl⟩
    · intro k ⟨n, s, hk⟩
      subst hk
      rw [reflEqCode_encodeTerm, encodeEqTheory_apply_encodeFinEq]
      exact hTh ⟨n, s, s⟩ (EqThClosure.refl n s)
    · intro k hk
      obtain ⟨⟨n, s, t⟩, he, rfl⟩ :=
        (encodeEqSet_eq_true_iff eSig (T : Set L.FinEquation) k).mp hk
      rw [symmEqCode_encodeFinEq, encodeEqTheory_apply_encodeFinEq]
      exact hTh ⟨n, t, s⟩ (EqThClosure.symm (EqThClosure.of_mem he))
    · intro p ⟨hp1, hp2, hm1, hm2⟩
      obtain ⟨⟨n₁, s₁, t₁⟩, he1, hcode1⟩ :=
        (encodeEqSet_eq_true_iff eSig (T : Set L.FinEquation) p.unpair.1).mp hp1
      obtain ⟨⟨n₂, s₂, t₂⟩, he2, hcode2⟩ :=
        (encodeEqSet_eq_true_iff eSig (T : Set L.FinEquation) p.unpair.2).mp hp2
      rw [← hcode1, ← hcode2] at hm1 hm2
      simp only [encodeFinEq_def, Nat.unpair_pair] at hm1 hm2
      subst hm1
      have ht : t₁ = s₂ := encodeTerm_injective eSig hm2
      subst ht
      have hp : p = Nat.pair (encodeFinEq eSig ⟨n₁, s₁, t₁⟩) (encodeFinEq eSig ⟨n₁, t₁, t₂⟩) := by
        rw [hcode1, hcode2, Nat.pair_unpair]
      rw [hp, transEqCode_encodeFinEq, encodeEqTheory_apply_encodeFinEq]
      exact hTh ⟨n₁, s₁, t₂⟩
        (EqThClosure.trans (EqThClosure.of_mem he1) (EqThClosure.of_mem he2))
    · intro p eqC tC t'C n0 sC s'C h
      rcases h with ⟨heqC, ⟨nt, t, ht⟩, ⟨nt', t', ht'⟩, hrepC⟩
      subst eqC tC t'C n0 sC s'C
      obtain ⟨⟨n, s, s'⟩, he, hcode⟩ :=
        (encodeEqSet_eq_true_iff eSig (T : Set L.FinEquation) p.unpair.1).mp heqC
      rw [← hcode] at ht ht' hrepC ⊢
      simp only [encodeFinEq_def, Nat.unpair_pair, Nat.pair_eq_pair] at ht ht' hrepC ⊢
      obtain ⟨rfl, ht⟩ := ht
      obtain ⟨rfl, ht'⟩ := ht'
      rw [← ht, ← ht'] at hrepC ⊢
      -- Semantic replacement: since `isRepTermCode` holds, `IsReplacementInstance s s' t t'`
      suffices hrep : IsReplacementInstance s s' t t' by
        change encodeEqTheory eSig T (encodeFinEq eSig ⟨nt', (t, t')⟩) = true
        rw [encodeEqTheory_apply_encodeFinEq]
        exact hTh ⟨nt', t, t'⟩ (EqThClosure.replace (EqThClosure.of_mem he) hrep)
      -- Recover `IsReplacementInstance s s' t t'` from `isRepTermCode` by structural induction
      clear heqC he hcode ht ht'
      induction t generalizing t' with
      | var i =>
        rw [isRepTermCode_def] at hrepC
        simp only [isRepTermBound_succ, encodeTerm_var, Nat.unpair_pair, Bool.and_eq_true,
          beq_iff_eq] at hrepC
        split_ifs at hrepC with hbase hhead
        · obtain ⟨hs, hs'⟩ := hbase
          change encodeTerm eSig (Term.var i) = encodeTerm eSig s at hs
          rw [encodeTerm_injective eSig hs, encodeTerm_injective eSig hs']
          exact IsReplacementInstance.here
        · simp at hhead
      | @func k₁ f₁ ts₁ ih =>
        rw [isRepTermCode_def] at hrepC
        simp only [isRepTermBound_succ, Bool.and_eq_true, beq_iff_eq] at hrepC
        split_ifs at hrepC with hbase hhead hlen
        · obtain ⟨hs, hs'⟩ := hbase
          rw [encodeTerm_injective eSig hs, encodeTerm_injective eSig hs']
          exact IsReplacementInstance.here
        · simp only [encodeTerm_func, Nat.unpair_pair] at hhead
          cases t' with
          | var i' =>
            simp [encodeTerm_var] at hhead
          | @func k₂ f₂ ts₂ =>
            simp only [encodeTerm_func, Nat.unpair_pair, @Encodable.encode_inj _ eSig,
              Sigma.mk.injEq, Encodable.encodek, Option.getD_some, List.length_ofFn,
              List.any_eq_true, List.mem_range] at hhead hlen hrepC
            obtain ⟨_, ⟨hk, hf⟩⟩ := hhead
            subst hk
            simp only [heq_eq_eq] at hf
            subst hf
            simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrepC
            obtain ⟨i₀, hi₀, hrec, hrest⟩ := hrepC
            refine IsReplacementInstance.arg f₁ ts₁ ts₂ ⟨i₀, hi₀⟩ ?_ ?_
            · apply ih ⟨i₀, hi₀⟩
              simp only [List.getD, List.getElem?_ofFn, hi₀, dite_eq_left, Option.getD_some] at hrec
              have hle_fuel : encodeTerm eSig (ts₁ ⟨i₀, hi₀⟩) + 1 ≤
                  encodeTerm eSig (Term.func f₁ ts₁) := by
                have hmem : encodeTerm eSig (ts₁ ⟨i₀, hi₀⟩) ∈
                    List.ofFn fun i ↦ encodeTerm eSig (ts₁ i) :=
                  List.mem_ofFn.mpr ⟨⟨i₀, hi₀⟩, rfl⟩
                have h1 : encodeTerm eSig (ts₁ ⟨i₀, hi₀⟩) ≤
                    Encodable.encode (List.ofFn fun i ↦ encodeTerm eSig (ts₁ i)) :=
                  mem_le_encode_list hmem
                rw [encodeTerm_func]
                simp only [Nat.pair]
                split_ifs <;> nlinarith
              exact isRepTermBound_of_le eSig _ _ (ts₁ ⟨i₀, hi₀⟩) _ _ hle_fuel hrec
            · intro j hj
              have hjne : (j : ℕ) ≠ i₀ := fun h ↦ hj (Fin.ext h)
              have hjj := hrest j.1 j.2
              simp only [hjne, ↓reduceIte, beq_iff_eq, List.getD, List.getElem?_ofFn, j.2,
                dite_eq_left, Option.getD_some] at hjj
              exact encodeTerm_injective eSig hjj
    · intro p eqC m sigmaEnc n0 sC s'C sigmaList h
      rcases h with ⟨heqC, hsigmaEnc, hsigmaLen, hsigmaTerms⟩
      subst eqC n0 sC s'C
      obtain ⟨⟨n, s, s'⟩, he, hcode⟩ :=
        (encodeEqSet_eq_true_iff eSig (T : Set L.FinEquation) p.unpair.1).mp heqC
      rw [← hcode] at hsigmaLen hsigmaTerms ⊢
      simp only [encodeFinEq_def, Nat.unpair_pair] at hsigmaLen hsigmaTerms ⊢
      have hvars : ∀ i : Fin n,
          ∃ tm : L.Term (Fin m), encodeTerm eSig tm = sigmaList.getD i.1 0 := by
        intro i
        obtain ⟨m', tm, htm⟩ := hsigmaTerms i.1 i.2
        simp only [Nat.pair_eq_pair] at htm
        obtain ⟨hm_eq, htm⟩ := htm
        subst hm_eq
        exact ⟨tm, htm⟩
      choose σ hσ using hvars
      have hlist_eq : (List.ofFn fun i : Fin n ↦ encodeTerm eSig (σ i)) = sigmaList := by
        apply List.ext_getElem
        · simp [hsigmaLen]
        · intro i hi1 hi2
          simp only [List.getElem_ofFn]
          rw [hσ ⟨i, hi2.trans_eq hsigmaLen⟩]
          simp [List.getD, hi2]
      have hsubst_s : substTermCode sigmaEnc (encodeTerm eSig s) =
          encodeTerm eSig (s.subst σ) := by
        rw [← hsigmaEnc, ← hlist_eq]
        exact substTermCode_encodeTerm eSig σ s
      have hsubst_s' : substTermCode sigmaEnc (encodeTerm eSig s') =
          encodeTerm eSig (s'.subst σ) := by
        rw [← hsigmaEnc, ← hlist_eq]
        exact substTermCode_encodeTerm eSig σ s'
      rw [hsubst_s, hsubst_s']
      change encodeEqTheory eSig T (encodeFinEq eSig ⟨m, s.subst σ, s'.subst σ⟩) = true
      rw [encodeEqTheory_apply_encodeFinEq]
      exact hTh ⟨m, s.subst σ, s'.subst σ⟩
        (EqThClosure.subst (EqThClosure.of_mem he) ⟨σ, rfl, rfl⟩)
    · intro k
      refine ⟨fun hk0 ↦ ?_, fun hkx ↦ ?_⟩
      · obtain ⟨e, he0, rfl⟩ := (encodeEqSet_eq_true_iff eSig Φ₀ k).mp hk0
        rw [encodeEqTheory_apply_encodeFinEq]
        exact hΦ₀ he0
      · obtain ⟨e, he, rfl⟩ :=
          (encodeEqSet_eq_true_iff eSig (T : Set L.FinEquation) k).mp hkx
        rw [encodeEqSet_apply_encodeFinEq]
        exact hΦ₁ he
  · rintro ⟨hvalid, hrefl, hsymm, htrans, hrep, hsubst, hbounds⟩
    let Φ : Set L.FinEquation := {e : L.FinEquation | x (encodeFinEq eSig e) = true}
    have hcode : encodeEqSet eSig Φ = x := by
      funext k
      cases hxk : x k with
      | true =>
        obtain ⟨e, rfl⟩ := hvalid k hxk
        simp [Φ, hxk]
      | false =>
        simp only [encodeEqSet_eq_false_iff, Φ, Set.mem_ofPred_eq]
        rintro e he rfl
        rw [hxk] at he
        cases he
    have hclosed : ∀ e : L.FinEquation, EqThClosure Φ e → e ∈ Φ := by
      intro e he
      induction he with
      | of_mem he => exact he
      | refl n s =>
        have h := hrefl (Nat.pair n (encodeTerm eSig s)) ⟨n, s, rfl⟩
        rwa [reflEqCode_encodeTerm] at h
      | symm _ ih =>
        have h := hsymm _ ih
        rwa [symmEqCode_encodeFinEq] at h
      | @trans n s t u _ _ ih₁ ih₂ =>
        simp only [Φ, Set.mem_ofPred_eq] at ih₁ ih₂
        have h := htrans (Nat.pair (encodeFinEq eSig ⟨n, s, t⟩) (encodeFinEq eSig ⟨n, t, u⟩))
          ⟨by simpa only [Nat.unpair_pair] using ih₁,
           by simpa only [Nat.unpair_pair] using ih₂,
           by simp [transMatchCode_def, encodeFinEq_def]⟩
        rwa [transEqCode_encodeFinEq] at h
      | @replace n s s' t t' _ hrepInst ih =>
        simp only [Φ, Set.mem_ofPred_eq] at ih
        have h := hrep (Nat.pair (encodeFinEq eSig ⟨n, s, s'⟩)
          (Nat.pair (encodeTerm eSig t) (encodeTerm eSig t')))
          ⟨by simpa [encodeFinEq_def] using ih,
           by simpa [encodeFinEq_def] using ⟨n, t, rfl⟩,
           by simpa [encodeFinEq_def] using ⟨n, t', rfl⟩,
           by simpa [encodeFinEq_def] using isRepTermCode_of_isReplacementInstance eSig hrepInst⟩
        change x (encodeFinEq eSig ⟨n, t, t'⟩) = true
        simpa [encodeFinEq_def] using h
      | @subst e e' _ hsub ih =>
        simp only [Φ, Set.mem_ofPred_eq] at ih
        obtain ⟨σ, ht, ht'⟩ := hsub
        rcases e with ⟨n, s, s'⟩
        rcases e' with ⟨m, t, t'⟩
        dsimp only at ht ht'
        let sigmaList := List.ofFn fun i : Fin n ↦ encodeTerm eSig (σ i)
        let sigmaEnc := Encodable.encode sigmaList
        have h := hsubst (Nat.pair (encodeFinEq eSig ⟨n, s, s'⟩) (Nat.pair m sigmaEnc))
          ⟨by simpa [encodeFinEq_def] using ih,
           by simp only [Nat.unpair_pair, sigmaEnc, Encodable.encodek, Option.getD_some],
           by simp only [Nat.unpair_pair, sigmaEnc, Encodable.encodek, Option.getD_some,
                sigmaList, List.length_ofFn, encodeFinEq_def],
           fun i hi ↦ by
             simp only [encodeFinEq_def, Nat.unpair_pair] at hi ⊢
             simp only [sigmaEnc, Encodable.encodek, Option.getD_some, List.getD, sigmaList,
               List.length_ofFn, hi, List.getElem?_eq_getElem, List.getElem_ofFn]
             exact ⟨m, σ ⟨i, hi⟩, rfl⟩⟩
        have hs1 : substTermCode sigmaEnc (encodeTerm eSig s) = encodeTerm eSig (s.subst σ) :=
          substTermCode_encodeTerm eSig σ s
        have hs2 : substTermCode sigmaEnc (encodeTerm eSig s') = encodeTerm eSig (s'.subst σ) :=
          substTermCode_encodeTerm eSig σ s'
        change x (encodeFinEq eSig ⟨m, t, t'⟩) = true
        rw [ht, ht']
        simpa [encodeFinEq_def, hs1, hs2] using h
    let T : EqTheory L := ⟨Φ, fun _ he ↦ hclosed _
      ((eqThClosure_iff_mem_closure Φ _).mpr ((EqTheory.mem_closure_iff).mpr he))⟩
    refine ⟨T, ⟨?_, ?_⟩, hcode⟩
    · intro e he0
      have h0 : encodeEqSet eSig Φ₀ (encodeFinEq eSig e) = true :=
        (encodeEqSet_apply_encodeFinEq eSig Φ₀ e).mpr he0
      exact (hbounds (encodeFinEq eSig e)).1 h0
    · intro e he
      have h1 : encodeEqSet eSig Φ₁ (encodeFinEq eSig e) = true :=
        (hbounds (encodeFinEq eSig e)).2 he
      exact (encodeEqSet_apply_encodeFinEq eSig Φ₁ e).mp h1

/-- Characterization of the coded interval `codedEqInterval eSig T₀ T₁` in Cantor space `ℕ → Bool`
in terms of the seven conditions of Lemma 3.1. -/
theorem mem_codedEqInterval_iff (eSig : Encodable (Σ k, L.Functions k))
    (T₀ T₁ : EqTheory L) (x : ℕ → Bool) :
    x ∈ codedEqInterval eSig T₀ T₁ ↔
      (∀ k : ℕ, x k = true → ValidEqCode eSig k) ∧
      (∀ k : ℕ, ValidTermCode eSig k → x (reflEqCode k) = true) ∧
      (∀ k : ℕ, x k = true → x (symmEqCode k) = true) ∧
      (∀ p : ℕ, (x p.unpair.1 = true ∧ x p.unpair.2 = true ∧ transMatchCode p) →
        x (transEqCode p) = true) ∧
      (∀ p : ℕ,
        let eqC := p.unpair.1
        let tC := p.unpair.2.unpair.1
        let t'C := p.unpair.2.unpair.2
        let n := eqC.unpair.1
        let sC := eqC.unpair.2.unpair.1
        let s'C := eqC.unpair.2.unpair.2
        (x eqC = true ∧ ValidTermCode eSig (Nat.pair n tC) ∧
          ValidTermCode eSig (Nat.pair n t'C) ∧ isRepTermCode sC s'C tC t'C = true) →
          x (Nat.pair n (Nat.pair tC t'C)) = true) ∧
      (∀ p : ℕ,
        let eqC := p.unpair.1
        let m := p.unpair.2.unpair.1
        let sigmaEnc := p.unpair.2.unpair.2
        let n := eqC.unpair.1
        let sC := eqC.unpair.2.unpair.1
        let s'C := eqC.unpair.2.unpair.2
        let sigmaList := (Encodable.decode (α := List ℕ) sigmaEnc).getD []
        (x eqC = true ∧ Encodable.encode sigmaList = sigmaEnc ∧ sigmaList.length = n ∧
          ∀ i < n, ValidTermCode eSig (Nat.pair m (sigmaList.getD i 0))) →
          x (Nat.pair m
            (Nat.pair (substTermCode sigmaEnc sC) (substTermCode sigmaEnc s'C))) = true) ∧
      (∀ k : ℕ, (encodeEqTheory eSig T₀ k = true → x k = true) ∧
        (x k = true → encodeEqTheory eSig T₁ k = true)) := by
  rw [codedEqInterval_eq_codedEqSetInterval]
  exact mem_codedEqSetInterval_iff eSig (T₀ : Set L.FinEquation) (T₁ : Set L.FinEquation) x

/-- **Lemma 3.1 (arbitrary equation-set bounds)**: for any effectively presented countable
language `L` (`[Primcodable (Σ k, L.Functions k)]` with primitive-recursive `Sigma.fst`) and sets
`Φ₀, Φ₁ : Set L.FinEquation`, `codedEqSetInterval inferInstance Φ₀ Φ₁` is $\Pi^0_1$ in
`realJoin (encodeEqSet inferInstance Φ₀) (encodeEqSet inferInstance Φ₁)`. -/
theorem setInterval_isPi0In_one (L : FirstOrder.Language.{u, v})
    [Primcodable (Σ k, L.Functions k)]
    (hfst : Primrec (Sigma.fst : (Σ k, L.Functions k) → ℕ))
    (Φ₀ Φ₁ : Set L.FinEquation) :
    IsPi0In 1 (realJoin (encodeEqSet (L := L) inferInstance Φ₀)
      (encodeEqSet (L := L) inferInstance Φ₁))
      (codedEqSetInterval (L := L) inferInstance Φ₀ Φ₁) := by
  let eSig : Encodable (Σ k, L.Functions k) := inferInstance
  let a₀ := encodeEqSet eSig Φ₀
  let a₁ := encodeEqSet eSig Φ₁
  let a := realJoin a₀ a₁
  have hvalidEq : PrimrecPred (ValidEqCode eSig) := primrecPred_validEqCode L hfst
  have hvalidTerm : PrimrecPred (ValidTermCode eSig) := primrecPred_validTermCode L hfst
  -- 1. Valid equation code condition: Π⁰₁(a)
  have h1 : IsPi0In 1 a {x : ℕ → Bool | ∀ k : ℕ, x k = true → ValidEqCode eSig k} := by
    rw [isPi0In_one_iff]
    refine ⟨fun k ↦ {x : ℕ → Bool | x k = true}ᶜ ∪ {x : ℕ → Bool | ValidEqCode eSig k},
      (isRecFam_query_left a .id).himp (isRecFam_of_primrecPred a hvalidEq), ?_⟩
    ext x
    simp [imp_iff_not_or]
  -- 2. Reflexivity condition: Π⁰₁(a)
  have h2 : IsPi0In 1 a
      {x : ℕ → Bool | ∀ k : ℕ, ValidTermCode eSig k → x (reflEqCode k) = true} := by
    rw [isPi0In_one_iff]
    refine ⟨fun k ↦ {x : ℕ → Bool | ValidTermCode eSig k}ᶜ ∪
        {x : ℕ → Bool | x (reflEqCode k) = true},
      (isRecFam_of_primrecPred a hvalidTerm).himp (isRecFam_query_left a primrec_reflEqCode), ?_⟩
    ext x
    simp [imp_iff_not_or]
  -- 3. Symmetry condition: Π⁰₁(a)
  have h3 : IsPi0In 1 a {x : ℕ → Bool | ∀ k : ℕ, x k = true → x (symmEqCode k) = true} := by
    rw [isPi0In_one_iff]
    refine ⟨fun k ↦ {x : ℕ → Bool | x k = true}ᶜ ∪ {x : ℕ → Bool | x (symmEqCode k) = true},
      (isRecFam_query_left a .id).himp (isRecFam_query_left a primrec_symmEqCode), ?_⟩
    ext x
    simp [imp_iff_not_or]
  -- 4. Transitivity condition: Π⁰₁(a)
  have h4 : IsPi0In 1 a {x : ℕ → Bool | ∀ p : ℕ,
      (x p.unpair.1 = true ∧ x p.unpair.2 = true ∧ transMatchCode p) →
        x (transEqCode p) = true} := by
    rw [isPi0In_one_iff]
    let R₁ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x p.unpair.1 = true}
    let R₂ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x p.unpair.2 = true}
    let R₃ : ℕ → Set (ℕ → Bool) := fun p ↦ Set.ofPred fun _ : ℕ → Bool ↦ transMatchCode p
    let R₄ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (transEqCode p) = true}
    have hR₁ : IsRecFam a R₁ := isRecFam_query_left a (Primrec.fst.comp Primrec.unpair)
    have hR₂ : IsRecFam a R₂ := isRecFam_query_left a (Primrec.snd.comp Primrec.unpair)
    have hR₃ : IsRecFam a R₃ :=
      isRecFam_of_primrecPred a primrecPred_transMatchCode
    have hR₄ : IsRecFam a R₄ := isRecFam_query_left a primrec_transEqCode
    refine ⟨fun p ↦ (R₁ p ∩ (R₂ p ∩ R₃ p))ᶜ ∪ R₄ p,
      (hR₁.inter (hR₂.inter hR₃)).himp hR₄, ?_⟩
    ext x
    simp only [R₁, R₂, R₃, R₄, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact forall_congr' fun _ ↦ imp_iff_not_or
  -- 5. Replacement condition: Π⁰₁(a)
  have h5 : IsPi0In 1 a {x : ℕ → Bool | ∀ p : ℕ,
      let eqC := p.unpair.1
      let tC := p.unpair.2.unpair.1
      let t'C := p.unpair.2.unpair.2
      let n := eqC.unpair.1
      let sC := eqC.unpair.2.unpair.1
      let s'C := eqC.unpair.2.unpair.2
      (x eqC = true ∧ ValidTermCode eSig (Nat.pair n tC) ∧
        ValidTermCode eSig (Nat.pair n t'C) ∧ isRepTermCode sC s'C tC t'C = true) →
        x (Nat.pair n (Nat.pair tC t'C)) = true} := by
    rw [isPi0In_one_iff]
    let gEq : ℕ → ℕ := fun p ↦ p.unpair.1
    let gT : ℕ → ℕ := fun p ↦ Nat.pair p.unpair.1.unpair.1 p.unpair.2.unpair.1
    let gT' : ℕ → ℕ := fun p ↦ Nat.pair p.unpair.1.unpair.1 p.unpair.2.unpair.2
    let gOut : ℕ → ℕ := fun p ↦
      Nat.pair p.unpair.1.unpair.1 (Nat.pair p.unpair.2.unpair.1 p.unpair.2.unpair.2)
    have hgEq : Primrec gEq := Primrec.fst.comp Primrec.unpair
    have hgT : Primrec gT :=
      Primrec₂.natPair.comp
        (Primrec.fst.comp <| Primrec.unpair.comp hgEq)
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
    have hgT' : Primrec gT' :=
      Primrec₂.natPair.comp
        (Primrec.fst.comp <| Primrec.unpair.comp hgEq)
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
    have hgOut : Primrec gOut :=
      Primrec₂.natPair.comp
        (Primrec.fst.comp <| Primrec.unpair.comp hgEq)
        (Primrec₂.natPair.comp
          (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))
    have hRepPred : PrimrecPred fun p : ℕ ↦
        ValidTermCode eSig (gT p) ∧ ValidTermCode eSig (gT' p) ∧
          isRepTermCode p.unpair.1.unpair.2.unpair.1 p.unpair.1.unpair.2.unpair.2
            p.unpair.2.unpair.1 p.unpair.2.unpair.2 = true := by
      refine (hvalidTerm.comp hgT).and ((hvalidTerm.comp hgT').and ?_)
      have harg : Primrec fun p : ℕ ↦
          ((p.unpair.1.unpair.2.unpair.1, p.unpair.1.unpair.2.unpair.2),
            (p.unpair.2.unpair.1, p.unpair.2.unpair.2)) :=
        ((Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
            Primrec.unpair.comp hgEq).pair
          (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
            Primrec.unpair.comp hgEq)).pair
          ((Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair).pair
           (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))
      exact (Primrec.eq.comp (primrec_isRepTermCode.comp harg) (Primrec.const true)).of_eq
        fun p ↦ by simp
    let R₁ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (gEq p) = true}
    let R₂ : ℕ → Set (ℕ → Bool) := fun p ↦ Set.ofPred fun _ : ℕ → Bool ↦
      ValidTermCode eSig (gT p) ∧ ValidTermCode eSig (gT' p) ∧
        isRepTermCode p.unpair.1.unpair.2.unpair.1 p.unpair.1.unpair.2.unpair.2
          p.unpair.2.unpair.1 p.unpair.2.unpair.2 = true
    let R₃ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (gOut p) = true}
    refine ⟨fun p ↦ (R₁ p ∩ R₂ p)ᶜ ∪ R₃ p,
      ((isRecFam_query_left a hgEq).inter (isRecFam_of_primrecPred a hRepPred)).himp
        (isRecFam_query_left a hgOut), ?_⟩
    ext x
    simp only [R₁, R₂, R₃, gEq, gT, gT', gOut, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact forall_congr' fun _ ↦ imp_iff_not_or
  -- 6. Substitution condition: Π⁰₁(a)
  have h6 : IsPi0In 1 a {x : ℕ → Bool | ∀ p : ℕ,
      let eqC := p.unpair.1
      let m := p.unpair.2.unpair.1
      let sigmaEnc := p.unpair.2.unpair.2
      let n := eqC.unpair.1
      let sC := eqC.unpair.2.unpair.1
      let s'C := eqC.unpair.2.unpair.2
      let sigmaList := (Encodable.decode (α := List ℕ) sigmaEnc).getD []
      (x eqC = true ∧ Encodable.encode sigmaList = sigmaEnc ∧ sigmaList.length = n ∧
        ∀ i < n, ValidTermCode eSig (Nat.pair m (sigmaList.getD i 0))) →
        x (Nat.pair m (Nat.pair (substTermCode sigmaEnc sC)
          (substTermCode sigmaEnc s'C))) = true} := by
    rw [isPi0In_one_iff]
    let decList : ℕ → List ℕ := fun e ↦ (Encodable.decode (α := List ℕ) e).getD []
    have hdec : Primrec decList :=
      Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const [])
    let gEq : ℕ → ℕ := fun p ↦ p.unpair.1
    let gM : ℕ → ℕ := fun p ↦ p.unpair.2.unpair.1
    let gSig : ℕ → ℕ := fun p ↦ p.unpair.2.unpair.2
    let gOut : ℕ → ℕ := fun p ↦
      Nat.pair p.unpair.2.unpair.1
        (Nat.pair (substTermCode p.unpair.2.unpair.2 p.unpair.1.unpair.2.unpair.1)
          (substTermCode p.unpair.2.unpair.2 p.unpair.1.unpair.2.unpair.2))
    have hgEq : Primrec gEq := Primrec.fst.comp Primrec.unpair
    have hgM : Primrec gM :=
      Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair
    have hgSig : Primrec gSig :=
      Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair
    have hgOut : Primrec gOut :=
      Primrec₂.natPair.comp hgM
        (Primrec₂.natPair.comp
          (primrec_substTermCode.comp hgSig
            (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
              Primrec.unpair.comp hgEq))
          (primrec_substTermCode.comp hgSig
            (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
              Primrec.unpair.comp hgEq)))
    have hSubstPred : PrimrecPred fun p : ℕ ↦
        Encodable.encode (decList (gSig p)) = gSig p ∧
          (decList (gSig p)).length = (gEq p).unpair.1 ∧
          ∀ i < (gEq p).unpair.1,
            ValidTermCode eSig (Nat.pair (gM p) ((decList (gSig p)).getD i 0)) := by
      have hp1 : PrimrecPred fun p : ℕ ↦ Encodable.encode (decList (gSig p)) = gSig p :=
        Primrec.eq.comp (Primrec.encode.comp (hdec.comp hgSig)) hgSig
      have hp2 : PrimrecPred fun p : ℕ ↦ (decList (gSig p)).length = (gEq p).unpair.1 :=
        Primrec.eq.comp (Primrec.list_length.comp (hdec.comp hgSig))
          (Primrec.fst.comp <| Primrec.unpair.comp hgEq)
      have hallRel : PrimrecRel fun (i p : ℕ) ↦
          ValidTermCode eSig (Nat.pair (gM p) ((decList (gSig p)).getD i 0)) :=
        hvalidTerm.comp (Primrec₂.natPair.comp (hgM.comp Primrec.snd)
          ((Primrec.list_getD 0).comp (hdec.comp (hgSig.comp Primrec.snd)) Primrec.fst))
      have hex : PrimrecPred fun p : ℕ ↦
          ∃ i < (gEq p).unpair.1,
            ¬ValidTermCode eSig (Nat.pair (gM p) ((decList (gSig p)).getD i 0)) :=
        (PrimrecRel.exists_lt hallRel.not).comp
          (Primrec.fst.comp <| Primrec.unpair.comp hgEq) Primrec.id
      have hp3 : PrimrecPred fun p : ℕ ↦
          ∀ i < (gEq p).unpair.1,
            ValidTermCode eSig (Nat.pair (gM p) ((decList (gSig p)).getD i 0)) :=
        hex.not.of_eq fun p ↦ by simp
      exact hp1.and (hp2.and hp3)
    let R₁ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (gEq p) = true}
    let R₂ : ℕ → Set (ℕ → Bool) := fun p ↦ Set.ofPred fun _ : ℕ → Bool ↦
      Encodable.encode (decList (gSig p)) = gSig p ∧
        (decList (gSig p)).length = (gEq p).unpair.1 ∧
        ∀ i < (gEq p).unpair.1, ValidTermCode eSig (Nat.pair (gM p) ((decList (gSig p)).getD i 0))
    let R₃ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (gOut p) = true}
    refine ⟨fun p ↦ (R₁ p ∩ R₂ p)ᶜ ∪ R₃ p,
      ((isRecFam_query_left a hgEq).inter (isRecFam_of_primrecPred a hSubstPred)).himp
        (isRecFam_query_left a hgOut), ?_⟩
    ext x
    simp only [R₁, R₂, R₃, gEq, gM, gSig, gOut, decList, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact forall_congr' fun _ ↦ imp_iff_not_or
  -- 7. Interval bounds Φ₀ ⊆ Φ ⊆ Φ₁: Π⁰₁(a₀ ⊕ a₁)
  have h7 : IsPi0In 1 a {x : ℕ → Bool | ∀ k : ℕ,
      (a₀ k = true → x k = true) ∧ (x k = true → a₁ k = true)} := by
    rw [isPi0In_one_iff]
    have ha0 : IsRecFam a (fun k ↦ Set.ofPred fun _ : ℕ → Bool ↦ a₀ k = true) :=
      (isRecFam_query_right a₀ .id).join_left
    have ha1 : IsRecFam a (fun k ↦ Set.ofPred fun _ : ℕ → Bool ↦ a₁ k = true) :=
      (isRecFam_query_right a₁ .id).join_right
    have hx : IsRecFam a (fun k ↦ {x : ℕ → Bool | x k = true}) :=
      isRecFam_query_left a .id
    refine ⟨fun k ↦ ((Set.ofPred fun _ : ℕ → Bool ↦ a₀ k = true)ᶜ ∪ {x | x k = true}) ∩
        ({x | x k = true}ᶜ ∪ (Set.ofPred fun _ : ℕ → Bool ↦ a₁ k = true)),
      (ha0.himp hx).inter (hx.himp ha1), ?_⟩
    ext x
    simp [imp_iff_not_or]
  have hall :=
    h1.inter_one (h2.inter_one (h3.inter_one (h4.inter_one (h5.inter_one (h6.inter_one h7)))))
  have heq : codedEqSetInterval eSig Φ₀ Φ₁ =
      {x : ℕ → Bool | ∀ k : ℕ, x k = true → ValidEqCode eSig k} ∩
      ({x : ℕ → Bool | ∀ k : ℕ, ValidTermCode eSig k → x (reflEqCode k) = true} ∩
      ({x : ℕ → Bool | ∀ k : ℕ, x k = true → x (symmEqCode k) = true} ∩
      ({x : ℕ → Bool | ∀ p : ℕ, (x p.unpair.1 = true ∧ x p.unpair.2 = true ∧ transMatchCode p) →
        x (transEqCode p) = true} ∩
      ({x : ℕ → Bool | ∀ p : ℕ,
        let eqC := p.unpair.1
        let tC := p.unpair.2.unpair.1
        let t'C := p.unpair.2.unpair.2
        let n := eqC.unpair.1
        let sC := eqC.unpair.2.unpair.1
        let s'C := eqC.unpair.2.unpair.2
        (x eqC = true ∧ ValidTermCode eSig (Nat.pair n tC) ∧
          ValidTermCode eSig (Nat.pair n t'C) ∧ isRepTermCode sC s'C tC t'C = true) →
          x (Nat.pair n (Nat.pair tC t'C)) = true} ∩
      ({x : ℕ → Bool | ∀ p : ℕ,
        let eqC := p.unpair.1
        let m := p.unpair.2.unpair.1
        let sigmaEnc := p.unpair.2.unpair.2
        let n := eqC.unpair.1
        let sC := eqC.unpair.2.unpair.1
        let s'C := eqC.unpair.2.unpair.2
        let sigmaList := (Encodable.decode (α := List ℕ) sigmaEnc).getD []
        (x eqC = true ∧ Encodable.encode sigmaList = sigmaEnc ∧ sigmaList.length = n ∧
          ∀ i < n, ValidTermCode eSig (Nat.pair m (sigmaList.getD i 0))) →
          x (Nat.pair m (Nat.pair (substTermCode sigmaEnc sC)
            (substTermCode sigmaEnc s'C))) = true} ∩
      {x : ℕ → Bool | ∀ k : ℕ,
        (a₀ k = true → x k = true) ∧ (x k = true → a₁ k = true)}))))) := by
    ext x
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using
      mem_codedEqSetInterval_iff eSig Φ₀ Φ₁ x
  rwa [heq]

/-- **Lemma 3.1**: for any effectively presented countable language
`L` (`[Primcodable (Σ k, L.Functions k)]` with primitive-recursive arity map `Sigma.fst`) and
equational theories `T₀, T₁ : EqTheory L`, the coded interval
`codedEqInterval inferInstance T₀ T₁` is $\Pi^0_1$ in
`realJoin (encodeEqTheory inferInstance T₀) (encodeEqTheory inferInstance T₁)`. -/
theorem interval_isPi0In_one (L : FirstOrder.Language.{u, v})
    [Primcodable (Σ k, L.Functions k)]
    (hfst : Primrec (Sigma.fst : (Σ k, L.Functions k) → ℕ))
    (T₀ T₁ : EqTheory L) :
    IsPi0In 1 (realJoin (encodeEqTheory (L := L) inferInstance T₀)
      (encodeEqTheory (L := L) inferInstance T₁))
      (codedEqInterval (L := L) inferInstance T₀ T₁) := by
  rw [codedEqInterval_eq_codedEqSetInterval, encodeEqTheory_def, encodeEqTheory_def]
  exact setInterval_isPi0In_one L hfst (T₀ : Set L.FinEquation) (T₁ : Set L.FinEquation)

/-- Oracle real encoding finite prefixes `(List.range (B + 1)).map (sigArityCode eSig)` of the
signature arity function for an arbitrary countable signature. -/
noncomputable def sigArityPrefixReal (eSig : Encodable (Σ k, L.Functions k)) : ℕ → Bool :=
  fun p ↦ by
    classical
    exact decide
      (Encodable.encode ((List.range (p.unpair.1 + 1)).map (sigArityCode eSig)) = p.unpair.2)

lemma sigArityPrefixReal_pair_iff (eSig : Encodable (Σ k, L.Functions k)) (B c : ℕ) :
    sigArityPrefixReal eSig (Nat.pair B c) = true ↔
      Encodable.encode ((List.range (B + 1)).map (sigArityCode eSig)) = c := by
  simp [sigArityPrefixReal]

lemma natPair_le_natPair {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    Nat.pair a b ≤ Nat.pair c d := by
  simp only [Nat.pair]
  split_ifs <;> nlinarith

private lemma isTermCodeBound_congr_prefix (eSig : Encodable (Σ k, L.Functions k))
    (B fuel n tC : ℕ) (htC : tC ≤ B) :
    isTermCodeBound (sigArityCode eSig) fuel n tC =
      isTermCodeBound
        (fun s ↦ ((Encodable.decode (α := List ℕ)
          (Encodable.encode ((List.range (B + 1)).map (sigArityCode eSig)))).getD []).getD s 0)
        fuel n tC := by
  induction fuel generalizing tC with
  | zero => rfl
  | succ fuel ih =>
    simp only [Encodable.encodek, Option.getD_some] at ih
    simp only [isTermCodeBound_succ, Encodable.encodek, Option.getD_some]
    split_ifs with h0 h1
    · rfl
    · have hsym_le : tC.unpair.2.unpair.1 ≤ B :=
        le_trans (Nat.unpair_left_le _) (le_trans (Nat.unpair_right_le _) htC)
      have hsym_lt : tC.unpair.2.unpair.1 < B + 1 := Nat.lt_succ_of_le hsym_le
      have hget : ((List.range (B + 1)).map (sigArityCode eSig)).getD tC.unpair.2.unpair.1 0 =
          sigArityCode eSig tC.unpair.2.unpair.1 := by
        simp [List.getD, hsym_lt]
      rw [hget]
      cases Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2 with
      | none => rfl
      | some args =>
        cases sigArityCode eSig tC.unpair.2.unpair.1 with
        | zero => rfl
        | succ k =>
          dsimp only
          by_cases henc : (Encodable.encode args == tC.unpair.2.unpair.2) = true
          · simp only [henc, Bool.true_and]
            by_cases hlen : (args.length == k) = true
            · simp only [hlen, Bool.true_and]
              rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
              refine ⟨fun hall c hc ↦ ?_, fun hall c hc ↦ ?_⟩
              · have hcB : c ≤ B := by
                  have h1 := mem_le_encode_list hc
                  rw [beq_iff_eq.mp henc] at h1
                  exact le_trans h1 (le_trans (Nat.unpair_right_le _)
                    (le_trans (Nat.unpair_right_le _) htC))
                rw [← ih c hcB]
                exact hall c hc
              · have hcB : c ≤ B := by
                  have h1 := mem_le_encode_list hc
                  rw [beq_iff_eq.mp henc] at h1
                  exact le_trans h1 (le_trans (Nat.unpair_right_le _)
                    (le_trans (Nat.unpair_right_le _) htC))
                rw [ih c hcB]
                exact hall c hc
            · simp [hlen]
          · simp [henc]
    · rfl

/-- Bounded term-code checker parameterized by an encoded arity-table prefix `c`. -/
def isTermCodeWithTable (c k : ℕ) : Bool :=
  isTermCodeBound (fun s ↦ ((Encodable.decode (α := List ℕ) c).getD []).getD s 0)
    (k.unpair.2 + 1) k.unpair.1 k.unpair.2

theorem primrec_isTermCodeWithTable : Primrec₂ isTermCodeWithTable := by
  let stepFn : ℕ → ℕ × List ℕ → List ℕ := fun c acc ↦
    let fuel := acc.1 + 1
    let prev := acc.2
    (List.range (fuel + 1)).map fun k ↦
      let n := k.unpair.1
      let tC := k.unpair.2
      bif tC.unpair.1 == 0 then
        bif decide (tC.unpair.2 < n) then 1 else 0
      else bif tC.unpair.1 == 1 then
        let sym := tC.unpair.2.unpair.1
        let argsEnc := tC.unpair.2.unpair.2
        let args := (Encodable.decode (α := List ℕ) argsEnc).getD []
        let aCode := ((Encodable.decode (α := List ℕ) c).getD []).getD sym 0
        bif aCode != 0 && Encodable.encode args == argsEnc && args.length == aCode - 1 &&
            args.all (fun child ↦ prev.getD (Nat.pair n child) 0 == 1) then 1 else 0
      else 0
  have hstep : Primrec₂ stepFn := by
    have hdecList : Primrec fun z : ℕ ↦ (Encodable.decode (α := List ℕ) z).getD [] :=
      Primrec.option_getD.comp (Primrec.decode (α := List ℕ)) (Primrec.const [])
    have hrng : Primrec fun p : ℕ × (ℕ × List ℕ) ↦ List.range (p.2.1 + 1 + 1) :=
      Primrec.list_range.comp (Primrec.succ.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
    refine Primrec.list_map hrng ?_
    have hc : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.1.1 := Primrec.fst.comp Primrec.fst
    have hprev : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.2 := Primrec.snd
    have hn : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.1 :=
      Primrec.fst.comp <| Primrec.unpair.comp hk
    have htC : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2 :=
      Primrec.snd.comp <| Primrec.unpair.comp hk
    have h0 : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2.unpair.1 == 0 :=
      Primrec.beq.comp (Primrec.fst.comp <| Primrec.unpair.comp htC) (Primrec.const 0)
    have h0pred : PrimrecPred fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦
        r.2.unpair.2.unpair.2 < r.2.unpair.1 :=
      Primrec.nat_lt.comp (Primrec.snd.comp <| Primrec.unpair.comp htC) hn
    have h0dec : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦
        decide (r.2.unpair.2.unpair.2 < r.2.unpair.1) := by
      rcases h0pred with ⟨inst, hinst⟩
      exact hinst.of_eq fun r ↦ by simp
    have h0val : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦
        bif decide (r.2.unpair.2.unpair.2 < r.2.unpair.1) then (1 : ℕ) else 0 :=
      Primrec.cond h0dec (Primrec.const 1) (Primrec.const 0)
    have h1 : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2.unpair.1 == 1 :=
      Primrec.beq.comp (Primrec.fst.comp <| Primrec.unpair.comp htC) (Primrec.const 1)
    have hsym : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2.unpair.2.unpair.1 :=
      Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp htC
    have hargsEnc : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦ r.2.unpair.2.unpair.2.unpair.2 :=
      Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp htC
    have hargs : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦
        (Encodable.decode (α := List ℕ) r.2.unpair.2.unpair.2.unpair.2).getD [] :=
      hdecList.comp hargsEnc
    have haCode : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦
        ((Encodable.decode (α := List ℕ) r.1.1).getD []).getD r.2.unpair.2.unpair.2.unpair.1 0 :=
      (Primrec.list_getD 0).comp (hdecList.comp hc) hsym
    have hallRel : PrimrecRel fun (child : ℕ) (r : (ℕ × (ℕ × List ℕ)) × ℕ) ↦
        (r.1.2.2.getD (Nat.pair r.2.unpair.1 child) 0 == 1) = true :=
      PrimrecPred.of_eq
        (Primrec.eq.comp
          ((Primrec.list_getD 0).comp (hprev.comp Primrec.snd)
            (Primrec₂.natPair.comp (hn.comp Primrec.snd) Primrec.fst))
          (Primrec.const 1))
        fun _ ↦ beq_iff_eq.symm
    have hall : PrimrecPred fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦
        ((Encodable.decode (α := List ℕ) r.2.unpair.2.unpair.2.unpair.2).getD []).all
          (fun child ↦ r.1.2.2.getD (Nat.pair r.2.unpair.1 child) 0 == 1) = true :=
      ((PrimrecRel.forall_mem_list hallRel).comp hargs Primrec.id).of_eq fun r ↦
        List.all_eq_true.symm
    have hallBool : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦
        ((Encodable.decode (α := List ℕ) r.2.unpair.2.unpair.2.unpair.2).getD []).all
          (fun child ↦ r.1.2.2.getD (Nat.pair r.2.unpair.1 child) 0 == 1) := by
      rcases hall with ⟨inst, hinst⟩
      exact hinst.of_eq fun _ ↦ Bool.eq_iff_iff.mpr (by simp [List.all_eq_true])
    have hcond1 : Primrec fun r : (ℕ × (ℕ × List ℕ)) × ℕ ↦
        let args := (Encodable.decode (α := List ℕ) r.2.unpair.2.unpair.2.unpair.2).getD []
        let aCode :=
          ((Encodable.decode (α := List ℕ) r.1.1).getD []).getD r.2.unpair.2.unpair.2.unpair.1 0
        aCode != 0 && Encodable.encode args == r.2.unpair.2.unpair.2.unpair.2 &&
          args.length == aCode - 1 &&
          args.all (fun child ↦ r.1.2.2.getD (Nat.pair r.2.unpair.1 child) 0 == 1) :=
      Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.not.comp (Primrec.beq.comp haCode (Primrec.const 0)))
            (Primrec.beq.comp (Primrec.encode.comp hargs) hargsEnc))
          (Primrec.beq.comp (Primrec.list_length.comp hargs)
            (Primrec.nat_sub.comp haCode (Primrec.const 1))))
        hallBool
    exact Primrec.cond h0 h0val
      (Primrec.cond h1 (Primrec.cond hcond1 (Primrec.const 1) (Primrec.const 0)) (Primrec.const 0))
  let tblFn : ℕ → ℕ → List ℕ := fun c fuel ↦
    Nat.rec [] (fun f prev ↦ stepFn c (f, prev)) fuel
  have htblFn : Primrec₂ tblFn := Primrec.nat_rec (Primrec.const []) hstep
  have htbl_getD : ∀ (c fuel k : ℕ), k ≤ fuel →
      (tblFn c fuel).getD k 0 =
        if isTermCodeBound (fun s ↦ ((Encodable.decode (α := List ℕ) c).getD []).getD s 0)
            fuel k.unpair.1 k.unpair.2 then 1 else 0 := by
    intro c fuel
    induction fuel with
    | zero =>
      intro k _
      simp [tblFn, isTermCodeBound_zero]
    | succ fuel ih =>
      intro k hk
      have hklt : k < fuel + 1 + 1 := Nat.lt_succ_of_le hk
      dsimp only [tblFn, stepFn]
      simp only [List.getD, List.getElem?_map, List.getElem?_range hklt, Option.map_some,
        Option.getD_some, isTermCodeBound_succ]
      by_cases h0 : (k.unpair.2.unpair.1 == 0) = true
      · simp only [h0, Bool.cond_true, ↓reduceIte]
        by_cases hlt : k.unpair.2.unpair.2 < k.unpair.1 <;> simp [hlt]
      · simp only [h0, Bool.false_eq_true, Bool.cond_false, ↓reduceIte]
        by_cases h1 : (k.unpair.2.unpair.1 == 1) = true
        · simp only [h1, Bool.cond_true, ↓reduceIte]
          cases hdec : Encodable.decode (α := List ℕ) k.unpair.2.unpair.2.unpair.2 with
          | none =>
            simp only [Option.getD_none]
            have hne0 : 0 ≠ k.unpair.2.unpair.2.unpair.2 := by
              intro h0'
              have hdec0 : Encodable.decode (α := List ℕ) 0 = some ([] : List ℕ) :=
                Encodable.encodek []
              rw [← h0', hdec0] at hdec
              cases hdec
            simp [hne0]
          | some args =>
            simp only [Option.getD_some]
            rcases hac : ((Encodable.decode (α := List ℕ) c).getD []).getD
              k.unpair.2.unpair.2.unpair.1 0 with _ | m
            · simp only [List.getD] at hac
              rw [hac]
              rfl
            · simp only [List.getD] at hac
              rw [hac]
              simp only [Nat.add_sub_cancel]
              by_cases henc : (Encodable.encode args == k.unpair.2.unpair.2.unpair.2) = true
              · simp only [henc, Bool.true_and]
                by_cases hlen : (args.length == m) = true
                · simp only [hlen, Bool.true_and]
                  have hmem_eq : ∀ child ∈ args,
                      ((tblFn c fuel)[Nat.pair k.unpair.1 child]?.getD 0 == 1) =
                      isTermCodeBound
                        (fun s ↦ ((Encodable.decode (α := List ℕ) c).getD [])[s]?.getD 0)
                        fuel k.unpair.1 child := by
                    intro child hchild
                    have hle : Nat.pair k.unpair.1 child ≤ fuel := by
                      have hchild_le : child ≤ k.unpair.2.unpair.2.unpair.2 := by
                        have h1 := mem_le_encode_list hchild
                        rw [beq_iff_eq.mp henc] at h1
                        exact h1
                      have h2 := Nat.unpair_right_le k.unpair.2.unpair.2
                      have hlt_snd : child < k.unpair.2 := by
                        have h1' : k.unpair.2.unpair.1 = 1 := beq_iff_eq.mp h1
                        set b := k.unpair.2.unpair.2
                        have hp := Nat.pair_unpair k.unpair.2
                        rw [← hp, h1']
                        simp only [Nat.pair]
                        split_ifs <;> nlinarith
                      have hlt_k : Nat.pair k.unpair.1 child < k := by
                        set a := k.unpair.1
                        set b := k.unpair.2
                        have hp := Nat.pair_unpair k
                        rw [← hp]
                        simp only [Nat.pair]
                        split_ifs <;> nlinarith
                      omega
                    have hih := ih (Nat.pair k.unpair.1 child) hle
                    simp only [Nat.unpair_pair, List.getD] at hih
                    rw [hih]
                    split_ifs with hcond
                    · exact hcond.symm
                    · exact (Bool.eq_false_iff.mpr hcond).symm
                  have hm1 : (m + 1 != 0) = true := bne_iff_ne.mpr (Nat.succ_ne_zero m)
                  rw [hm1]
                  simp only [Bool.true_and]
                  have hall_eq : args.all (fun child ↦
                      (tblFn c fuel)[Nat.pair k.unpair.1 child]?.getD 0 == 1) =
                      args.all (fun child ↦ isTermCodeBound
                        (fun s ↦ ((Encodable.decode (α := List ℕ) c).getD [])[s]?.getD 0)
                        fuel k.unpair.1 child) := by
                    apply Bool.eq_iff_iff.mpr
                    simp only [List.all_eq_true]
                    exact ⟨fun h x hx ↦ (congrArg (· = true) (hmem_eq x hx)).mp (h x hx),
                      fun h x hx ↦ (congrArg (· = true) (hmem_eq x hx)).mpr (h x hx)⟩
                  dsimp only [tblFn, stepFn] at hall_eq
                  simp only [List.getD] at hall_eq
                  rw [hall_eq]
                  split_ifs with hcond
                  · rw [hcond]; rfl
                  · rw [Bool.eq_false_iff.mpr hcond]; rfl
                · simp [hlen]
              · simp [henc]
        · simp [h1]
  have heval : Primrec fun p : ℕ × ℕ ↦ (tblFn p.1 (p.2 + 1)).getD p.2 0 :=
    (Primrec.list_getD 0).comp
      (htblFn.comp Primrec.fst (Primrec.succ.comp Primrec.snd)) Primrec.snd
  have heq : (fun p : ℕ × ℕ ↦ isTermCodeWithTable p.1 p.2) =
      (fun p ↦ (tblFn p.1 (p.2 + 1)).getD p.2 0 == 1) := by
    funext p
    dsimp only [isTermCodeWithTable]
    rw [htbl_getD p.1 (p.2 + 1) p.2 (Nat.le_succ _)]
    have hbound : isTermCodeBound
        (fun s ↦ ((Encodable.decode (α := List ℕ) p.1).getD []).getD s 0)
        (p.2 + 1) p.2.unpair.1 p.2.unpair.2 =
      isTermCodeBound
        (fun s ↦ ((Encodable.decode (α := List ℕ) p.1).getD []).getD s 0)
        (p.2.unpair.2 + 1) p.2.unpair.1 p.2.unpair.2 := by
      have hge : p.2.unpair.2 + 1 ≤ p.2 + 1 := Nat.succ_le_succ (Nat.unpair_right_le _)
      suffices hmono : ∀ f₁ f₂ n tC, tC < f₁ → f₁ ≤ f₂ →
          isTermCodeBound (fun s ↦ ((Encodable.decode (α := List ℕ) p.1).getD []).getD s 0)
            f₁ n tC =
          isTermCodeBound (fun s ↦ ((Encodable.decode (α := List ℕ) p.1).getD []).getD s 0)
            f₂ n tC from
        (hmono (p.2.unpair.2 + 1) (p.2 + 1) p.2.unpair.1 p.2.unpair.2 (Nat.lt_succ_self _) hge).symm
      intro f₁
      induction f₁ with
      | zero => intro _ _ _ hlt; omega
      | succ f₁ ih =>
        intro f₂ n tC hlt hle
        obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
        simp only [isTermCodeBound_succ]
        split_ifs with h0 h1
        · rfl
        · cases Encodable.decode (α := List ℕ) tC.unpair.2.unpair.2 with
          | none => rfl
          | some args =>
            cases ((Encodable.decode (α := List ℕ) p.1).getD []).getD tC.unpair.2.unpair.1 0 with
            | zero => rfl
            | succ m =>
              dsimp only
              by_cases henc : (Encodable.encode args == tC.unpair.2.unpair.2) = true
              · simp only [henc, Bool.true_and]
                by_cases hlen : (args.length == m) = true
                · simp only [hlen, Bool.true_and]
                  have htC_snd_lt : tC.unpair.2 < tC := by
                    have h1' : tC.unpair.1 = 1 := beq_iff_eq.mp h1
                    set b := tC.unpair.2
                    have hp := Nat.pair_unpair tC
                    rw [← hp, h1']
                    simp only [Nat.pair]
                    split_ifs <;> nlinarith
                  have hmem_eq : ∀ child ∈ args,
                      isTermCodeBound
                        (fun s ↦ ((Encodable.decode (α := List ℕ) p.1).getD []).getD s 0)
                        f₁ n child =
                      isTermCodeBound
                        (fun s ↦ ((Encodable.decode (α := List ℕ) p.1).getD []).getD s 0)
                        f₂' n child := by
                    intro child hchild
                    have hc_lt : child < f₁ := by
                      have h1 := mem_le_encode_list hchild
                      rw [beq_iff_eq.mp henc] at h1
                      have h2 := Nat.unpair_right_le tC.unpair.2
                      omega
                    exact ih f₂' n child hc_lt (Nat.le_of_succ_le_succ hle)
                  clear henc hlen
                  induction args with
                  | nil => rfl
                  | cons hd tl ih_l =>
                    simp only [List.all_cons]
                    rw [hmem_eq hd (List.mem_cons_self ..),
                      ih_l (fun x hx ↦ hmem_eq x (List.mem_cons_of_mem _ hx))]
                · simp [hlen]
              · simp [henc]
        · rfl
    rw [hbound]
    cases isTermCodeBound
      (fun s ↦ ((Encodable.decode (α := List ℕ) p.1).getD []).getD s 0)
      (p.2.unpair.2 + 1) p.2.unpair.1 p.2.unpair.2 <;> simp
  exact Primrec.of_eq (Primrec.beq.comp heval (Primrec.const 1)) fun p ↦ (congrFun heq p).symm

lemma validTermCode_iff_withTable (eSig : Encodable (Σ k, L.Functions k)) (B k : ℕ)
    (hkB : k ≤ B) :
    ValidTermCode eSig k ↔
      ∀ c : ℕ, sigArityPrefixReal eSig (Nat.pair B c) = true → isTermCodeWithTable c k = true := by
  rw [validTermCode_iff_isTermCodeBound,
    isTermCodeBound_congr_prefix eSig B (k.unpair.2 + 1) k.unpair.1 k.unpair.2
      (le_trans (Nat.unpair_right_le k) hkB)]
  refine ⟨fun h c hc ↦ ?_, fun h ↦ h _ ((sigArityPrefixReal_pair_iff eSig B _).mpr rfl)⟩
  rw [sigArityPrefixReal_pair_iff] at hc
  subst hc
  exact h

lemma not_validTermCode_iff_withTable (eSig : Encodable (Σ k, L.Functions k)) (B k : ℕ)
    (hkB : k ≤ B) :
    ¬ ValidTermCode eSig k ↔
      ∀ c : ℕ, sigArityPrefixReal eSig (Nat.pair B c) = true → isTermCodeWithTable c k = false := by
  rw [validTermCode_iff_isTermCodeBound,
    isTermCodeBound_congr_prefix eSig B (k.unpair.2 + 1) k.unpair.1 k.unpair.2
      (le_trans (Nat.unpair_right_le k) hkB)]
  refine ⟨fun h c hc ↦ ?_, fun h ↦ ?_⟩
  · rw [sigArityPrefixReal_pair_iff] at hc
    subst hc
    cases hb : isTermCodeWithTable _ k
    · rfl
    · exact absurd hb h
  · intro htrue
    have hfalse := h _ ((sigArityPrefixReal_pair_iff eSig B _).mpr rfl)
    simp only [isTermCodeWithTable] at hfalse
    rw [htrue] at hfalse
    cases hfalse

end GodelCoding

end Papers.arxiv_2603_27203
