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

public import Papers.arxiv_2603_27203.EquationalIntervals

/-!
# Cardinality Dichotomies for Equational Theory Intervals and Subvariety Lattices

Formalizes Lemma 3.1 in both the arbitrary equation-set form
(`setInterval_isPi0In_one_of_countable`) and the exact-oracle equational-theory form
(`interval_isPi0In_one_of_countable`, relative to `realJoin (encodeEqTheory _ T₀)
(encodeEqTheory _ T₁)`), Lemma 3.2 (`interval_card_dichotomy`), Lemma 3.3
(`extensions_card_dichotomy`), and Theorem 3.4 (`variety_interval_card_dichotomy`,
`subvarieties_card_dichotomy`) of Aguilera, Bezhanishvili, and Takahashi (*The Cardinalities of
Intervals of Equational Theories and Logics*, `arXiv:2603.27203v2`).
-/

public section

open FirstOrder FirstOrder.Language Cardinal CategoryTheory

namespace Papers.arxiv_2603_27203

universe u v w

section GodelCoding

variable {L : FirstOrder.Language.{u, v}}

private theorem isPi0In_symm_eqCode (a : ℕ → Bool) :
    IsPi0In 1 a {x : ℕ → Bool | ∀ k : ℕ, x k = true → x (symmEqCode k) = true} := by
  rw [isPi0In_one_iff]
  let R₁ : ℕ → Set (ℕ → Bool) := fun k ↦ {x | x k = true}
  let R₂ : ℕ → Set (ℕ → Bool) := fun k ↦ {x | x (symmEqCode k) = true}
  refine ⟨fun k ↦ (R₁ k)ᶜ ∪ R₂ k,
    (isRecFam_query_left a Primrec.id).himp (isRecFam_query_left a primrec_symmEqCode), ?_⟩
  ext x
  simp [R₁, R₂, imp_iff_not_or]

private theorem isPi0In_trans_eqCode (a : ℕ → Bool) :
    IsPi0In 1 a {x : ℕ → Bool | ∀ p : ℕ,
      (x p.unpair.1 = true ∧ x p.unpair.2 = true ∧ transMatchCode p) →
        x (transEqCode p) = true} := by
  rw [isPi0In_one_iff]
  let R₁ : ℕ → Set (ℕ → Bool) := fun p ↦
    ({x | x p.unpair.1 = true} ∩ {x | x p.unpair.2 = true}) ∩
      Set.ofPred fun _ : ℕ → Bool ↦ transMatchCode p
  let R₂ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (transEqCode p) = true}
  have hR₁ : IsRecFam a R₁ :=
    ((isRecFam_query_left a (Primrec.fst.comp Primrec.unpair)).inter
      (isRecFam_query_left a (Primrec.snd.comp Primrec.unpair))).inter
      (isRecFam_of_primrecPred a primrecPred_transMatchCode)
  refine ⟨fun p ↦ (R₁ p)ᶜ ∪ R₂ p,
    hR₁.himp (isRecFam_query_left a primrec_transEqCode), ?_⟩
  ext x
  simp [R₁, R₂, imp_iff_not_or, or_assoc]

/-- **Lemma 3.1 (countable signature, arbitrary equation-set bounds)**: for any countable language
`L` (`[Countable (Σ k, L.Functions k)]`) and equation sets `Φ₀, Φ₁ : Set L.FinEquation`, the
coded interval `codedEqSetInterval eSig Φ₀ Φ₁` is $\Pi^0_1$ in the join of the signature arity
oracle and the codes of `Φ₀` and `Φ₁`. -/
theorem setInterval_isPi0In_one_of_countable [Countable (Σ k, L.Functions k)]
    (Φ₀ Φ₁ : Set L.FinEquation) :
    IsPi0In 1 (realJoin (sigArityPrefixReal (L := L) (Encodable.ofCountable _))
      (realJoin (encodeEqSet (L := L) (Encodable.ofCountable _) Φ₀)
        (encodeEqSet (L := L) (Encodable.ofCountable _) Φ₁)))
      (codedEqSetInterval (L := L) (Encodable.ofCountable _) Φ₀ Φ₁) := by
  let eSig : Encodable (Σ k, L.Functions k) := Encodable.ofCountable _
  let aAr := sigArityPrefixReal (L := L) eSig
  let a₀ := encodeEqSet (L := L) eSig Φ₀
  let a₁ := encodeEqSet (L := L) eSig Φ₁
  let a := realJoin aAr (realJoin a₀ a₁)
  have htable : PrimrecRel fun (p c : ℕ) ↦ isTermCodeWithTable c p = true :=
    Primrec.eq.comp (primrec_isTermCodeWithTable.comp Primrec.snd Primrec.fst) (Primrec.const true)
  have htableF : PrimrecRel fun (p c : ℕ) ↦ isTermCodeWithTable c p = false :=
    Primrec.eq.comp (primrec_isTermCodeWithTable.comp Primrec.snd Primrec.fst) (Primrec.const false)
  have horacle : ∀ (gB : ℕ → ℕ), Primrec gB →
      IsRecFam a (fun p : ℕ ↦ Set.ofPred fun _ : ℕ → Bool ↦
        aAr (Nat.pair (gB p.unpair.1) p.unpair.2) = true) := fun gB hgB ↦
    (isRecFam_query_right aAr
      (Primrec₂.natPair.comp (hgB.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp Primrec.unpair))).join_left
  -- 1. Valid equation code condition: Π⁰₁(a)
  have h1 : IsPi0In 1 a {x : ℕ → Bool | ∀ k : ℕ, x k = true → ValidEqCode eSig k} := by
    rw [isPi0In_one_iff]
    let g₁ : ℕ → ℕ := fun k ↦ Nat.pair k.unpair.1 k.unpair.2.unpair.1
    let g₂ : ℕ → ℕ := fun k ↦ Nat.pair k.unpair.1 k.unpair.2.unpair.2
    have hg₁ : Primrec g₁ :=
      Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
    have hg₂ : Primrec g₂ :=
      Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
    have hle₁ : ∀ k : ℕ, g₁ k ≤ k := fun k ↦
      (natPair_le_natPair le_rfl (Nat.unpair_left_le _)).trans_eq (Nat.pair_unpair k)
    have hle₂ : ∀ k : ℕ, g₂ k ≤ k := fun k ↦
      (natPair_le_natPair le_rfl (Nat.unpair_right_le _)).trans_eq (Nat.pair_unpair k)
    let R₁ : ℕ → Set (ℕ → Bool) := fun q ↦ {x | x q.unpair.1 = true}
    let R₂ : ℕ → Set (ℕ → Bool) := fun q ↦ Set.ofPred fun _ : ℕ → Bool ↦
      aAr (Nat.pair q.unpair.1 q.unpair.2) = true
    let R₃ : ℕ → Set (ℕ → Bool) := fun q ↦ Set.ofPred fun _ : ℕ → Bool ↦
      isTermCodeWithTable q.unpair.2 (g₁ q.unpair.1) = true ∧
        isTermCodeWithTable q.unpair.2 (g₂ q.unpair.1) = true
    have hR₁ : IsRecFam a R₁ := isRecFam_query_left a (Primrec.fst.comp Primrec.unpair)
    have hR₂ : IsRecFam a R₂ := horacle id Primrec.id
    have hR₃ : IsRecFam a R₃ :=
      isRecFam_of_primrecPred a
        ((htable.comp (hg₁.comp (Primrec.fst.comp Primrec.unpair))
            (Primrec.snd.comp Primrec.unpair)).and
          (htable.comp (hg₂.comp (Primrec.fst.comp Primrec.unpair))
            (Primrec.snd.comp Primrec.unpair)))
    refine ⟨fun q ↦ (R₁ q ∩ R₂ q)ᶜ ∪ R₃ q, (hR₁.inter hR₂).himp hR₃, ?_⟩
    ext x
    simp only [R₁, R₂, R₃, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_inter_iff, Set.mem_ofPred_eq, validEqCode_iff]
    refine ⟨?_, ?_⟩
    · intro h q
      by_cases hxk : x q.unpair.1 = true
      · by_cases har : aAr (Nat.pair q.unpair.1 q.unpair.2) = true
        · right
          obtain ⟨hv1, hv2⟩ := h q.unpair.1 hxk
          exact ⟨(validTermCode_iff_withTable eSig q.unpair.1 (g₁ q.unpair.1)
              (hle₁ q.unpair.1)).mp hv1 _ har,
            (validTermCode_iff_withTable eSig q.unpair.1 (g₂ q.unpair.1)
              (hle₂ q.unpair.1)).mp hv2 _ har⟩
        · left; exact fun h' ↦ har h'.2
      · left; exact fun h' ↦ hxk h'.1
    · intro h k hxk
      refine ⟨(validTermCode_iff_withTable eSig k (g₁ k) (hle₁ k)).mpr fun c hc ↦ ?_,
        (validTermCode_iff_withTable eSig k (g₂ k) (hle₂ k)).mpr fun c hc ↦ ?_⟩
      · have hq := h (Nat.pair k c)
        simp only [Nat.unpair_pair] at hq
        rcases hq with hnot | hok
        · exact absurd ⟨hxk, hc⟩ hnot
        · exact hok.1
      · have hq := h (Nat.pair k c)
        simp only [Nat.unpair_pair] at hq
        rcases hq with hnot | hok
        · exact absurd ⟨hxk, hc⟩ hnot
        · exact hok.2
  -- 2. Reflexivity condition: Π⁰₁(a)
  have h2 : IsPi0In 1 a
      {x : ℕ → Bool | ∀ k : ℕ, ValidTermCode eSig k → x (reflEqCode k) = true} := by
    rw [isPi0In_one_iff]
    let R₁ : ℕ → Set (ℕ → Bool) := fun q ↦ Set.ofPred fun _ : ℕ → Bool ↦
      aAr (Nat.pair q.unpair.1 q.unpair.2) = true
    let R₂ : ℕ → Set (ℕ → Bool) := fun q ↦ Set.ofPred fun _ : ℕ → Bool ↦
      isTermCodeWithTable q.unpair.2 q.unpair.1 = false
    let R₃ : ℕ → Set (ℕ → Bool) := fun q ↦ {x | x (reflEqCode q.unpair.1) = true}
    have hR₁ : IsRecFam a R₁ := horacle id Primrec.id
    have hR₂ : IsRecFam a R₂ :=
      isRecFam_of_primrecPred a (htableF.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))
    have hR₃ : IsRecFam a R₃ :=
      isRecFam_query_left a (primrec_reflEqCode.comp (Primrec.fst.comp Primrec.unpair))
    refine ⟨fun q ↦ (R₁ q)ᶜ ∪ (R₂ q ∪ R₃ q), hR₁.himp (hR₂.union hR₃), ?_⟩
    ext x
    simp only [R₁, R₂, R₃, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · intro h q
      by_cases har : aAr (Nat.pair q.unpair.1 q.unpair.2) = true
      · right
        by_cases hvk : ValidTermCode eSig q.unpair.1
        · right; exact h q.unpair.1 hvk
        · left
          exact (not_validTermCode_iff_withTable eSig q.unpair.1 q.unpair.1 le_rfl).mp hvk _ har
      · left; exact har
    · intro h k hvk
      let c := Encodable.encode ((List.range (k + 1)).map (sigArityCode eSig))
      have hq := h (Nat.pair k c)
      have har : aAr (Nat.pair k c) = true := (sigArityPrefixReal_pair_iff eSig k c).mpr rfl
      have ht : isTermCodeWithTable c k = true :=
        (validTermCode_iff_withTable eSig k k le_rfl).mp hvk c har
      simp only [Nat.unpair_pair] at hq
      rcases hq with hnot | hrest
      · exact absurd har hnot
      · rcases hrest with hfalse | hok
        · rw [ht] at hfalse; cases hfalse
        · exact hok
  -- 3. Symmetry condition: Π⁰₁(a)
  have h3 := isPi0In_symm_eqCode a
  -- 4. Transitivity condition: Π⁰₁(a)
  have h4 := isPi0In_trans_eqCode a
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
    have hleT : ∀ p : ℕ, gT p ≤ p := fun p ↦
      (natPair_le_natPair (Nat.unpair_left_le _)
        (Nat.unpair_left_le _)).trans_eq (Nat.pair_unpair p)
    have hleT' : ∀ p : ℕ, gT' p ≤ p := fun p ↦
      (natPair_le_natPair (Nat.unpair_left_le _)
        (Nat.unpair_right_le _)).trans_eq (Nat.pair_unpair p)
    have harg : Primrec fun q : ℕ ↦
        ((q.unpair.1.unpair.1.unpair.2.unpair.1, q.unpair.1.unpair.1.unpair.2.unpair.2),
          (q.unpair.1.unpair.2.unpair.1, q.unpair.1.unpair.2.unpair.2)) :=
      ((Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
          Primrec.unpair.comp (hgEq.comp (Primrec.fst.comp Primrec.unpair))).pair
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
          Primrec.unpair.comp (hgEq.comp (Primrec.fst.comp Primrec.unpair)))).pair
        ((Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
            Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)).pair
         (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
            Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
    let R₁ : ℕ → Set (ℕ → Bool) := fun q ↦
      {x | x (gEq q.unpair.1) = true} ∩
        Set.ofPred fun _ : ℕ → Bool ↦
          aAr (Nat.pair q.unpair.1 q.unpair.2) = true ∧
            isTermCodeWithTable q.unpair.2 (gT q.unpair.1) = true ∧
            isTermCodeWithTable q.unpair.2 (gT' q.unpair.1) = true ∧
            isRepTermCode q.unpair.1.unpair.1.unpair.2.unpair.1
              q.unpair.1.unpair.1.unpair.2.unpair.2
              q.unpair.1.unpair.2.unpair.1 q.unpair.1.unpair.2.unpair.2 = true
    let R₂ : ℕ → Set (ℕ → Bool) := fun q ↦ {x | x (gOut q.unpair.1) = true}
    have hR₁ : IsRecFam a R₁ :=
      (isRecFam_query_left a (hgEq.comp (Primrec.fst.comp Primrec.unpair))).inter
        ((horacle id Primrec.id).inter
          (isRecFam_of_primrecPred a
            ((htable.comp (hgT.comp (Primrec.fst.comp Primrec.unpair))
                (Primrec.snd.comp Primrec.unpair)).and
              ((htable.comp (hgT'.comp (Primrec.fst.comp Primrec.unpair))
                  (Primrec.snd.comp Primrec.unpair)).and
                ((Primrec.eq.comp (primrec_isRepTermCode.comp harg) (Primrec.const true)).of_eq
                  fun _ ↦ by simp)))))
    have hR₂ : IsRecFam a R₂ :=
      isRecFam_query_left a (hgOut.comp (Primrec.fst.comp Primrec.unpair))
    refine ⟨fun q ↦ (R₁ q)ᶜ ∪ R₂ q, hR₁.himp hR₂, ?_⟩
    ext x
    simp only [R₁, R₂, gEq, gT, gT', gOut, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · intro h q
      by_cases hxq : x q.unpair.1.unpair.1 = true
      · by_cases har : aAr (Nat.pair q.unpair.1 q.unpair.2) = true
        · by_cases ht1 : isTermCodeWithTable q.unpair.2
              (Nat.pair q.unpair.1.unpair.1.unpair.1 q.unpair.1.unpair.2.unpair.1) = true
          · by_cases ht2 : isTermCodeWithTable q.unpair.2
                (Nat.pair q.unpair.1.unpair.1.unpair.1 q.unpair.1.unpair.2.unpair.2) = true
            · by_cases hrep :
                  isRepTermCode q.unpair.1.unpair.1.unpair.2.unpair.1
                    q.unpair.1.unpair.1.unpair.2.unpair.2
                    q.unpair.1.unpair.2.unpair.1 q.unpair.1.unpair.2.unpair.2 = true
              · right
                have hv1 := (validTermCode_iff_withTable eSig q.unpair.1 _ (hleT q.unpair.1)).mpr
                  fun c hc ↦ by
                    have heq : c = q.unpair.2 := by
                      rw [sigArityPrefixReal_pair_iff] at hc har
                      rw [← hc, ← har]
                    subst heq; exact ht1
                have hv2 := (validTermCode_iff_withTable eSig q.unpair.1 _ (hleT' q.unpair.1)).mpr
                  fun c hc ↦ by
                    have heq : c = q.unpair.2 := by
                      rw [sigArityPrefixReal_pair_iff] at hc har
                      rw [← hc, ← har]
                    subst heq; exact ht2
                exact h q.unpair.1 ⟨hxq, hv1, hv2, hrep⟩
              · left; simp [hrep]
            · left; simp [ht2]
          · left; simp [ht1]
        · left; exact fun h' ↦ har h'.2.1
      · left; exact fun h' ↦ hxq h'.1
    · intro h p hprem
      rcases hprem with ⟨hxp, hv1, hv2, hrep⟩
      let c := Encodable.encode ((List.range (p + 1)).map (sigArityCode eSig))
      have har : aAr (Nat.pair p c) = true := (sigArityPrefixReal_pair_iff eSig p c).mpr rfl
      have ht1 := (validTermCode_iff_withTable eSig p _ (hleT p)).mp hv1 c har
      have ht2 := (validTermCode_iff_withTable eSig p _ (hleT' p)).mp hv2 c har
      have hq := h (Nat.pair p c)
      simp only [Nat.unpair_pair] at hq
      rcases hq with hnot | hok
      · exact absurd ⟨hxp, har, ht1, ht2, hrep⟩ hnot
      · exact hok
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
        x (Nat.pair m
          (Nat.pair (substTermCode sigmaEnc sC) (substTermCode sigmaEnc s'C))) = true} := by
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
    let gB : ℕ → ℕ := fun p ↦ Nat.pair p p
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
    have hgB : Primrec gB := Primrec₂.natPair.comp Primrec.id Primrec.id
    have hle_item : ∀ p i : ℕ,
        Encodable.encode (decList (gSig p)) = gSig p → i < (gEq p).unpair.1 →
        Nat.pair (gM p) ((decList (gSig p)).getD i 0) ≤ gB p := by
      intro p i henc _
      have hm_le : gM p ≤ p := le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)
      by_cases hlt : i < (decList (gSig p)).length
      · have hmem : (decList (gSig p)).getD i 0 ∈ decList (gSig p) := by
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        have h1 := mem_le_encode_list hmem
        rw [henc] at h1
        have h2 : gSig p ≤ p := le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)
        exact natPair_le_natPair hm_le (le_trans h1 h2)
      · have hnone : (decList (gSig p))[i]? = none :=
          List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hlt)
        simp only [List.getD, hnone, Option.getD_none]
        exact natPair_le_natPair hm_le (Nat.zero_le _)
    have hSubstPred : PrimrecPred fun q : ℕ ↦
        Encodable.encode (decList (gSig q.unpair.1)) = gSig q.unpair.1 ∧
          (decList (gSig q.unpair.1)).length = (gEq q.unpair.1).unpair.1 ∧
          ∀ i < (gEq q.unpair.1).unpair.1,
            isTermCodeWithTable q.unpair.2
              (Nat.pair (gM q.unpair.1) ((decList (gSig q.unpair.1)).getD i 0)) = true := by
      have hp1 : PrimrecPred fun q : ℕ ↦
          Encodable.encode (decList (gSig q.unpair.1)) = gSig q.unpair.1 :=
        Primrec.eq.comp
          (Primrec.encode.comp (hdec.comp (hgSig.comp (Primrec.fst.comp Primrec.unpair))))
          (hgSig.comp (Primrec.fst.comp Primrec.unpair))
      have hp2 : PrimrecPred fun q : ℕ ↦
          (decList (gSig q.unpair.1)).length = (gEq q.unpair.1).unpair.1 :=
        Primrec.eq.comp
          (Primrec.list_length.comp (hdec.comp (hgSig.comp (Primrec.fst.comp Primrec.unpair))))
          (Primrec.fst.comp <| Primrec.unpair.comp (hgEq.comp (Primrec.fst.comp Primrec.unpair)))
      have hallRel : PrimrecRel fun (i q : ℕ) ↦
          isTermCodeWithTable q.unpair.2
            (Nat.pair (gM q.unpair.1) ((decList (gSig q.unpair.1)).getD i 0)) = true :=
        htable.comp
          (Primrec₂.natPair.comp
            (hgM.comp (Primrec.fst.comp <| Primrec.unpair.comp Primrec.snd))
            ((Primrec.list_getD 0).comp
              (hdec.comp (hgSig.comp (Primrec.fst.comp <| Primrec.unpair.comp Primrec.snd)))
              Primrec.fst))
          (Primrec.snd.comp <| Primrec.unpair.comp Primrec.snd)
      have hex : PrimrecPred fun q : ℕ ↦
          ∃ i < (gEq q.unpair.1).unpair.1,
            ¬(isTermCodeWithTable q.unpair.2
              (Nat.pair (gM q.unpair.1) ((decList (gSig q.unpair.1)).getD i 0)) = true) :=
        (PrimrecRel.exists_lt hallRel.not).comp
          (Primrec.fst.comp <| Primrec.unpair.comp (hgEq.comp (Primrec.fst.comp Primrec.unpair)))
          Primrec.id
      have hp3 : PrimrecPred fun q : ℕ ↦
          ∀ i < (gEq q.unpair.1).unpair.1,
            isTermCodeWithTable q.unpair.2
              (Nat.pair (gM q.unpair.1) ((decList (gSig q.unpair.1)).getD i 0)) = true :=
        hex.not.of_eq fun q ↦ by simp
      exact hp1.and (hp2.and hp3)
    let R₁ : ℕ → Set (ℕ → Bool) := fun q ↦
      {x | x (gEq q.unpair.1) = true} ∩
        (Set.ofPred fun _ : ℕ → Bool ↦ aAr (Nat.pair (gB q.unpair.1) q.unpair.2) = true) ∩
        Set.ofPred fun _ : ℕ → Bool ↦
          Encodable.encode (decList (gSig q.unpair.1)) = gSig q.unpair.1 ∧
            (decList (gSig q.unpair.1)).length = (gEq q.unpair.1).unpair.1 ∧
            ∀ i < (gEq q.unpair.1).unpair.1,
              isTermCodeWithTable q.unpair.2
                (Nat.pair (gM q.unpair.1) ((decList (gSig q.unpair.1)).getD i 0)) = true
    let R₂ : ℕ → Set (ℕ → Bool) := fun q ↦ {x | x (gOut q.unpair.1) = true}
    have hR₁ : IsRecFam a R₁ :=
      ((isRecFam_query_left a (hgEq.comp (Primrec.fst.comp Primrec.unpair))).inter
        (horacle gB hgB)).inter (isRecFam_of_primrecPred a hSubstPred)
    have hR₂ : IsRecFam a R₂ :=
      isRecFam_query_left a (hgOut.comp (Primrec.fst.comp Primrec.unpair))
    refine ⟨fun q ↦ (R₁ q)ᶜ ∪ R₂ q, hR₁.himp hR₂, ?_⟩
    ext x
    simp only [R₁, R₂, gEq, gM, gSig, gOut, decList, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · intro h q
      by_cases hxq : x q.unpair.1.unpair.1 = true
      · by_cases har : aAr (Nat.pair (gB q.unpair.1) q.unpair.2) = true
        · by_cases hcond :
              Encodable.encode
                  ((Encodable.decode (α := List ℕ) q.unpair.1.unpair.2.unpair.2).getD []) =
                q.unpair.1.unpair.2.unpair.2 ∧
              ((Encodable.decode (α := List ℕ) q.unpair.1.unpair.2.unpair.2).getD []).length =
                q.unpair.1.unpair.1.unpair.1 ∧
              ∀ i < q.unpair.1.unpair.1.unpair.1,
                isTermCodeWithTable q.unpair.2
                  (Nat.pair q.unpair.1.unpair.2.unpair.1
                    (((Encodable.decode (α := List ℕ)
                      q.unpair.1.unpair.2.unpair.2).getD []).getD i 0)) = true
          · right
            obtain ⟨henc, hlen, hvars'⟩ := hcond
            have hvars : ∀ i < q.unpair.1.unpair.1.unpair.1,
                ValidTermCode eSig
                  (Nat.pair q.unpair.1.unpair.2.unpair.1
                    (((Encodable.decode (α := List ℕ)
                      q.unpair.1.unpair.2.unpair.2).getD []).getD i 0)) :=
              fun i hi ↦ (validTermCode_iff_withTable eSig (gB q.unpair.1) _
                (hle_item q.unpair.1 i henc hi)).mpr fun c hc ↦ by
                  have heq : c = q.unpair.2 := by
                    rw [sigArityPrefixReal_pair_iff] at hc har
                    rw [← hc, ← har]
                  subst heq
                  exact hvars' i hi
            exact h q.unpair.1 ⟨hxq, henc, hlen, hvars⟩
          · left; exact fun h' ↦ hcond h'.2
        · left; exact fun h' ↦ har h'.1.2
      · left; exact fun h' ↦ hxq h'.1.1
    · intro h p hprem
      rcases hprem with ⟨hxp, henc, hlen, hvars⟩
      let c := Encodable.encode ((List.range (gB p + 1)).map (sigArityCode eSig))
      have har : aAr (Nat.pair (gB p) c) = true :=
        (sigArityPrefixReal_pair_iff eSig (gB p) c).mpr rfl
      have hvars' : ∀ i < p.unpair.1.unpair.1,
          isTermCodeWithTable c
            (Nat.pair p.unpair.2.unpair.1
              (((Encodable.decode (α := List ℕ) p.unpair.2.unpair.2).getD []).getD i 0)) = true :=
        fun i hi ↦ (validTermCode_iff_withTable eSig (gB p) _ (hle_item p i henc hi)).mp
          (hvars i hi) c har
      have hq := h (Nat.pair p c)
      simp only [Nat.unpair_pair] at hq
      rcases hq with hnot | hok
      · exact absurd ⟨⟨hxp, har⟩, henc, hlen, hvars'⟩ hnot
      · exact hok
  -- 7. Interval bounds Φ₀ ⊆ Φ ⊆ Φ₁: Π⁰₁(aAr ⊕ (a₀ ⊕ a₁))
  have h7 : IsPi0In 1 a {x : ℕ → Bool | ∀ k : ℕ,
      (a₀ k = true → x k = true) ∧ (x k = true → a₁ k = true)} := by
    rw [isPi0In_one_iff]
    have ha0 : IsRecFam a (fun k ↦ Set.ofPred fun _ : ℕ → Bool ↦ a₀ k = true) :=
      (isRecFam_query_right a₀ .id).join_left.join_right
    have ha1 : IsRecFam a (fun k ↦ Set.ofPred fun _ : ℕ → Bool ↦ a₁ k = true) :=
      (isRecFam_query_right a₁ .id).join_right.join_right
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
          x (Nat.pair m
            (Nat.pair (substTermCode sigmaEnc sC) (substTermCode sigmaEnc s'C))) = true} ∩
      {x : ℕ → Bool | ∀ k : ℕ,
        (a₀ k = true → x k = true) ∧ (x k = true → a₁ k = true)}))))) := by
    ext x
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using
      mem_codedEqSetInterval_iff eSig Φ₀ Φ₁ x
  rwa [heq]

/-- For any equational theory `T₀`, a natural number `k` codes a valid term `(n, t)` iff the
reflexive equation code `reflEqCode k` belongs to `encodeEqTheory eSig T₀` (Lemma 3.1,
`\label{Lem interval Pi01}`: "$t$ is a well-founded term iff $t \approx t \in \Phi_0$"). -/
theorem validTermCode_iff_encodeEqTheory_refl (eSig : Encodable (Σ k, L.Functions k))
    (T₀ : EqTheory L) (k : ℕ) :
    ValidTermCode eSig k ↔ encodeEqTheory eSig T₀ (reflEqCode k) = true := by
  constructor
  · rintro ⟨n, t, rfl⟩
    rw [reflEqCode_encodeTerm, encodeEqTheory_apply_encodeFinEq]
    exact T₀.derives_mem (Derives.refl t)
  · intro h
    rw [encodeEqTheory_def, encodeEqSet_eq_true_iff] at h
    rcases h with ⟨⟨n, s, t⟩, _, heq⟩
    have hrefl : reflEqCode k = Nat.pair k.unpair.1 (Nat.pair k.unpair.2 k.unpair.2) := rfl
    rw [encodeFinEq_def, hrefl] at heq
    simp only [Nat.pair_eq_pair] at heq
    exact ⟨n, s, by rw [heq.2.1, heq.1, Nat.pair_unpair]⟩

/-- **Lemma 3.1 (`\label{Lem interval Pi01}`, exact-oracle countable-language form)**: for any
countable language `L` (`[Countable (Σ k, L.Functions k)]`) and equational theories
`T₀, T₁ : EqTheory L`, the coded interval `codedEqInterval eSig T₀ T₁` is $\Pi^0_1$ in the exact
oracle `realJoin (encodeEqTheory _ T₀) (encodeEqTheory _ T₁)`. -/
theorem interval_isPi0In_one_of_countable [Countable (Σ k, L.Functions k)]
    (T₀ T₁ : EqTheory L) :
    IsPi0In 1 (realJoin (encodeEqTheory (L := L) (Encodable.ofCountable _) T₀)
      (encodeEqTheory (L := L) (Encodable.ofCountable _) T₁))
      (codedEqInterval (L := L) (Encodable.ofCountable _) T₀ T₁) := by
  let eSig : Encodable (Σ k, L.Functions k) := Encodable.ofCountable _
  let a₀ := encodeEqTheory (L := L) eSig T₀
  let a₁ := encodeEqTheory (L := L) eSig T₁
  let a := realJoin a₀ a₁
  have hvalid : ∀ k : ℕ, ValidTermCode eSig k ↔ a₀ (reflEqCode k) = true :=
    validTermCode_iff_encodeEqTheory_refl eSig T₀
  -- 1. Valid equation code condition: Π⁰₁(a)
  have h1 : IsPi0In 1 a {x : ℕ → Bool | ∀ k : ℕ, x k = true → ValidEqCode eSig k} := by
    rw [isPi0In_one_iff]
    let g₁ : ℕ → ℕ := fun k ↦ Nat.pair k.unpair.1 k.unpair.2.unpair.1
    let g₂ : ℕ → ℕ := fun k ↦ Nat.pair k.unpair.1 k.unpair.2.unpair.2
    have hg₁ : Primrec g₁ :=
      Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
    have hg₂ : Primrec g₂ :=
      Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair)
    let R₁ : ℕ → Set (ℕ → Bool) := fun k ↦ {x | x k = true}
    let R₂ : ℕ → Set (ℕ → Bool) := fun k ↦
      Set.ofPred fun _ : ℕ → Bool ↦ a₀ (reflEqCode (g₁ k)) = true
    let R₃ : ℕ → Set (ℕ → Bool) := fun k ↦
      Set.ofPred fun _ : ℕ → Bool ↦ a₀ (reflEqCode (g₂ k)) = true
    refine ⟨fun k ↦ (R₁ k)ᶜ ∪ (R₂ k ∩ R₃ k),
      (isRecFam_query_left a .id).himp
        ((isRecFam_query_right a₀ (primrec_reflEqCode.comp hg₁)).join_left.inter
          (isRecFam_query_right a₀ (primrec_reflEqCode.comp hg₂)).join_left), ?_⟩
    ext x
    simp only [R₁, R₂, R₃, g₁, g₂, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_inter_iff, Set.mem_ofPred_eq, validEqCode_iff, hvalid]
    exact forall_congr' fun _ ↦ imp_iff_not_or
  -- 2. Reflexivity condition: Π⁰₁(a)
  have h2 : IsPi0In 1 a
      {x : ℕ → Bool | ∀ k : ℕ, ValidTermCode eSig k → x (reflEqCode k) = true} := by
    rw [isPi0In_one_iff]
    let R₁ : ℕ → Set (ℕ → Bool) := fun k ↦ Set.ofPred fun _ : ℕ → Bool ↦ a₀ (reflEqCode k) = true
    let R₂ : ℕ → Set (ℕ → Bool) := fun k ↦ {x | x (reflEqCode k) = true}
    refine ⟨fun k ↦ (R₁ k)ᶜ ∪ R₂ k,
      (isRecFam_query_right a₀ primrec_reflEqCode).join_left.himp
        (isRecFam_query_left a primrec_reflEqCode), ?_⟩
    ext x
    simp only [R₁, R₂, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, hvalid]
    exact forall_congr' fun _ ↦ imp_iff_not_or
  -- 3. Symmetry & 4. Transitivity conditions: Π⁰₁(a)
  have h3 := isPi0In_symm_eqCode a
  have h4 := isPi0In_trans_eqCode a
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
    have harg : Primrec fun p : ℕ ↦
        ((p.unpair.1.unpair.2.unpair.1, p.unpair.1.unpair.2.unpair.2),
          (p.unpair.2.unpair.1, p.unpair.2.unpair.2)) :=
      ((Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
          Primrec.unpair.comp hgEq).pair
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <|
          Primrec.unpair.comp hgEq)).pair
        ((Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair).pair
         (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp Primrec.unpair))
    have hRepPred : PrimrecPred fun p : ℕ ↦
        isRepTermCode p.unpair.1.unpair.2.unpair.1 p.unpair.1.unpair.2.unpair.2
          p.unpair.2.unpair.1 p.unpair.2.unpair.2 = true :=
      (Primrec.eq.comp (primrec_isRepTermCode.comp harg) (Primrec.const true)).of_eq
        fun _ ↦ by simp
    let R₁ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (gEq p) = true}
    let R₂ : ℕ → Set (ℕ → Bool) := fun p ↦
      Set.ofPred fun _ : ℕ → Bool ↦ a₀ (reflEqCode (gT p)) = true
    let R₃ : ℕ → Set (ℕ → Bool) := fun p ↦
      Set.ofPred fun _ : ℕ → Bool ↦ a₀ (reflEqCode (gT' p)) = true
    let R₄ : ℕ → Set (ℕ → Bool) := fun p ↦ Set.ofPred fun _ : ℕ → Bool ↦
      isRepTermCode p.unpair.1.unpair.2.unpair.1 p.unpair.1.unpair.2.unpair.2
        p.unpair.2.unpair.1 p.unpair.2.unpair.2 = true
    let R₅ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (gOut p) = true}
    refine ⟨fun p ↦ (R₁ p ∩ (R₂ p ∩ (R₃ p ∩ R₄ p)))ᶜ ∪ R₅ p,
      ((isRecFam_query_left a hgEq).inter
        ((isRecFam_query_right a₀ (primrec_reflEqCode.comp hgT)).join_left.inter
          ((isRecFam_query_right a₀ (primrec_reflEqCode.comp hgT')).join_left.inter
            (isRecFam_of_primrecPred a hRepPred)))).himp (isRecFam_query_left a hgOut), ?_⟩
    ext x
    simp only [R₁, R₂, R₃, R₄, R₅, gEq, gT, gT', gOut, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, hvalid]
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
        x (Nat.pair m
          (Nat.pair (substTermCode sigmaEnc sC) (substTermCode sigmaEnc s'C))) = true} := by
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
    let gItem : ℕ → ℕ := fun q ↦
      Nat.pair (gM q.unpair.1) ((decList (gSig q.unpair.1)).getD q.unpair.2 0)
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
    have hgItem : Primrec gItem :=
      Primrec₂.natPair.comp
        (hgM.comp (Primrec.fst.comp Primrec.unpair))
        ((Primrec.list_getD 0).comp
          (hdec.comp (hgSig.comp (Primrec.fst.comp Primrec.unpair)))
          (Primrec.snd.comp Primrec.unpair))
    have hp1 : PrimrecPred fun p : ℕ ↦ Encodable.encode (decList (gSig p)) = gSig p :=
      Primrec.eq.comp (Primrec.encode.comp (hdec.comp hgSig)) hgSig
    have hp2 : PrimrecPred fun p : ℕ ↦ (decList (gSig p)).length = (gEq p).unpair.1 :=
      Primrec.eq.comp (Primrec.list_length.comp (hdec.comp hgSig))
        (Primrec.fst.comp <| Primrec.unpair.comp hgEq)
    let R₁ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (gEq p) = true}
    let R₂ : ℕ → Set (ℕ → Bool) := fun p ↦
      Set.ofPred fun _ : ℕ → Bool ↦ Encodable.encode (decList (gSig p)) = gSig p
    let R₃ : ℕ → Set (ℕ → Bool) := fun p ↦
      Set.ofPred fun _ : ℕ → Bool ↦ (decList (gSig p)).length = (gEq p).unpair.1
    let Ritem : ℕ → Set (ℕ → Bool) := fun q ↦
      Set.ofPred fun _ : ℕ → Bool ↦ a₀ (reflEqCode (gItem q)) = true
    let R₄ : ℕ → Set (ℕ → Bool) := fun p ↦ ⋂ i < (gEq p).unpair.1, Ritem (Nat.pair p i)
    let R₅ : ℕ → Set (ℕ → Bool) := fun p ↦ {x | x (gOut p) = true}
    have hR₄ : IsRecFam a R₄ :=
      ((isRecFam_query_right a₀ (primrec_reflEqCode.comp hgItem)).join_left).ball_lt
        (Primrec.fst.comp <| Primrec.unpair.comp hgEq)
    refine ⟨fun p ↦ (R₁ p ∩ (R₂ p ∩ (R₃ p ∩ R₄ p)))ᶜ ∪ R₅ p,
      ((isRecFam_query_left a hgEq).inter
        ((isRecFam_of_primrecPred a hp1).inter
          ((isRecFam_of_primrecPred a hp2).inter hR₄))).himp
        (isRecFam_query_left a hgOut), ?_⟩
    ext x
    simp only [R₁, R₂, R₃, R₄, R₅, Ritem, gEq, gM, gSig, gOut, gItem, decList, Nat.unpair_pair,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      hvalid]
    exact forall_congr' fun _ ↦ imp_iff_not_or
  -- 7. Interval bounds T₀ ⊆ T ⊆ T₁: Π⁰₁(a₀ ⊕ a₁)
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
  have heq : codedEqInterval eSig T₀ T₁ =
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
          x (Nat.pair m
            (Nat.pair (substTermCode sigmaEnc sC) (substTermCode sigmaEnc s'C))) = true} ∩
      {x : ℕ → Bool | ∀ k : ℕ,
        (a₀ k = true → x k = true) ∧ (x k = true → a₁ k = true)}))))) := by
    ext x
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using
      mem_codedEqInterval_iff eSig T₀ T₁ x
  rwa [heq]

/-- **Lemma 3.2**: for any equational theories `T₀` and `T₁` in a
countable language `L`, the interval `Set.Icc T₀ T₁` has cardinality either `≤ ℵ₀` or
`2 ^ ℵ₀`. -/
theorem interval_card_dichotomy [Countable (Σ k, L.Functions k)]
    (T₀ T₁ : EqTheory L) :
    #(Set.Icc T₀ T₁) ≤ ℵ₀ ∨ #(Set.Icc T₀ T₁) = 2 ^ ℵ₀ := by
  let eSig : Encodable (Σ k, L.Functions k) := Encodable.ofCountable _
  have hpi := interval_isPi0In_one_of_countable (L := L) T₀ T₁
  have hcard : Cardinal.lift.{0, u} #(Set.Icc T₀ T₁) =
      Cardinal.lift.{u, 0} #(codedEqInterval eSig T₀ T₁) := by
    refine Cardinal.lift_mk_eq'.mpr ⟨Equiv.ofBijective
      (fun x ↦ ⟨encodeEqTheory eSig x.1, x.1, x.2, rfl⟩) ⟨?_, ?_⟩⟩
    · intro x y h
      exact Subtype.ext (encodeEqTheory_injective eSig (congrArg Subtype.val h))
    · rintro ⟨y, T, hT, rfl⟩
      exact ⟨⟨T, hT⟩, rfl⟩
  rcases hpi.card_dichotomy with hle | heq
  · left
    have hle' : Cardinal.lift.{0, u} #(Set.Icc T₀ T₁) ≤ Cardinal.lift.{0, u} ℵ₀ := by
      rw [hcard]
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u, 0}.mpr hle
    exact Cardinal.lift_le.mp hle'
  · right
    have heq' : Cardinal.lift.{0, u} #(Set.Icc T₀ T₁) = Cardinal.lift.{0, u} (2 ^ ℵ₀) := by
      rw [hcard, heq]
      simp only [Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0]
    exact Cardinal.lift_inj.mp heq'

/-- **Lemma 3.3**: every equational theory `T₀` in a countable language `L`
has either `≤ ℵ₀` or `2 ^ ℵ₀` many extensions. -/
theorem extensions_card_dichotomy [Countable (Σ k, L.Functions k)]
    (T₀ : EqTheory L) :
    #(EqTheoryExt T₀) ≤ ℵ₀ ∨ #(EqTheoryExt T₀) = 2 ^ ℵ₀ := by
  have heq : EqTheoryExt T₀ ≃ Set.Icc T₀ (⊤ : EqTheory L) :=
    (EqTheoryExt.orderIsoIci T₀).toEquiv.trans
      { toFun := fun ⟨T, hT⟩ ↦ ⟨T, hT, le_top⟩
        invFun := fun ⟨T, hT, _⟩ ↦ ⟨T, hT⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [Cardinal.mk_congr heq]
  exact interval_card_dichotomy T₀ ⊤

/-- Order-reversing bijection between `VarietyInterval 𝒱₀ 𝒱₁` and
`Set.Icc (eqTheoryOfClass 𝒱₁) (eqTheoryOfClass 𝒱₀)` when `𝒱₁` is a variety
(Birkhoff's HSP theorem). -/
theorem mk_varietyInterval_eq_mk_eqTheoryInterval
    (𝒱₀ : Set (Bundled.{max u w} L.Structure)) {𝒱₁ : Set (Bundled.{max u w} L.Structure)}
    (h𝒱₁ : IsEquationalVariety 𝒱₁) :
    Cardinal.lift.{u, max (max (u + 1) v) (w + 1)} #(VarietyInterval 𝒱₀ 𝒱₁) =
      Cardinal.lift.{max (max (u + 1) v) (w + 1), u}
        #(Set.Icc (eqTheoryOfClass 𝒱₁) (eqTheoryOfClass 𝒱₀)) := by
  refine Cardinal.lift_mk_eq'.mpr ⟨?_⟩
  exact
    { toFun := fun ⟨𝒱, _, h0, h1⟩ ↦
        ⟨eqTheoryOfClass 𝒱, eqTheoryOfClass_anti h1, eqTheoryOfClass_anti h0⟩
      invFun := fun ⟨T, h1, h0⟩ ↦
        ⟨modelsFinEquations.{u, v, max u w} (T : Set L.FinEquation),
          isEquationalVariety_modelsFinEquations _,
          subset_modelsFinEquations_iff_le_eqTheoryOfClass.mpr h0,
          calc modelsFinEquations.{u, v, max u w} (T : Set L.FinEquation)
              ⊆ modelsFinEquations.{u, v, max u w}
                  (eqTheoryOfClass 𝒱₁ : Set L.FinEquation) :=
                modelsFinEquations_anti h1
            _ = 𝒱₁ := modelsFinEquations_eqTheoryOfClass h𝒱₁⟩
      left_inv := fun ⟨𝒱, h𝒱, _, _⟩ ↦
        Subtype.ext (modelsFinEquations_eqTheoryOfClass h𝒱)
      right_inv := fun ⟨T, _, _⟩ ↦
        Subtype.ext (eqTheoryOfClass_modelsFinEquations.{u, v, w} T) }

/-- **Theorem 3.4 (`\label{TheoremVarieties}`, variety interval form)**: for any varieties `𝒱₀`
and `𝒱₁` in a countable language `L`, the interval `[𝒱₀, 𝒱₁]` of varieties has cardinality
`≤ ℵ₀` or `2 ^ ℵ₀`. -/
theorem variety_interval_card_dichotomy [Countable (Σ k, L.Functions k)]
    {𝒱₀ 𝒱₁ : Set (Bundled.{max u w} L.Structure)}
    (_h𝒱₀ : IsEquationalVariety 𝒱₀) (h𝒱₁ : IsEquationalVariety 𝒱₁) :
    #(VarietyInterval 𝒱₀ 𝒱₁) ≤ ℵ₀ ∨ #(VarietyInterval 𝒱₀ 𝒱₁) = 2 ^ ℵ₀ := by
  have hcard := mk_varietyInterval_eq_mk_eqTheoryInterval 𝒱₀ h𝒱₁
  rcases interval_card_dichotomy (eqTheoryOfClass 𝒱₁) (eqTheoryOfClass 𝒱₀) with hle | heq
  · left
    have hle' : Cardinal.lift.{u, max (max (u + 1) v) (w + 1)} #(VarietyInterval 𝒱₀ 𝒱₁) ≤
        Cardinal.lift.{u, max (max (u + 1) v) (w + 1)} ℵ₀ := by
      rw [hcard]
      simpa only [Cardinal.lift_aleph0] using
        Cardinal.lift_le.{max (max (u + 1) v) (w + 1), u}.mpr hle
    exact Cardinal.lift_le.mp hle'
  · right
    have heq' : Cardinal.lift.{u, max (max (u + 1) v) (w + 1)} #(VarietyInterval 𝒱₀ 𝒱₁) =
        Cardinal.lift.{u, max (max (u + 1) v) (w + 1)} (2 ^ ℵ₀) := by
      rw [hcard, heq]
      simp only [Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0]
    exact Cardinal.lift_inj.mp heq'

/-- The trivial variety of 1-element `L`-structures (defined by `x₀ = x₁`). -/
def trivialVariety (L : FirstOrder.Language.{u, v}) : Set (Bundled.{w} L.Structure) :=
  modelsFinEquations.{u, v, w} {EqTheory.collapseEquation L}

theorem isEquationalVariety_trivialVariety (L : FirstOrder.Language.{u, v}) :
    IsEquationalVariety (trivialVariety.{u, v, w} L) :=
  isEquationalVariety_modelsFinEquations _

theorem trivialVariety_subset_of_isEquationalVariety
    {𝒱 : Set (Bundled.{w} L.Structure)} (h𝒱 : IsEquationalVariety 𝒱) :
    trivialVariety.{u, v, w} L ⊆ 𝒱 := by
  intro A hA
  rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp h𝒱,
    mem_modelsFinEquations_iff]
  intro e _
  rw [satisfiesEquation_iff]
  intro v
  have hsub : ∀ a b : A, a = b := by
    intro a b
    have hsat := mem_modelsFinEquations_iff.mp hA (EqTheory.collapseEquation L)
      (Set.mem_singleton _)
    rw [EqTheory.collapseEquation_def, satisfiesEquation_iff] at hsat
    simpa using hsat ![a, b]
  exact hsub _ _

/-- **Theorem 3.4**: every variety `𝒱` in a countable language `L`
has either `≤ ℵ₀` or `2 ^ ℵ₀` many subvarieties. -/
theorem subvarieties_card_dichotomy [Countable (Σ k, L.Functions k)]
    {𝒱 : Set (Bundled.{max u w} L.Structure)} (h𝒱 : IsEquationalVariety 𝒱) :
    #({𝒱' : Set (Bundled.{max u w} L.Structure) | IsEquationalVariety 𝒱' ∧ 𝒱' ⊆ 𝒱}) ≤ ℵ₀ ∨
      #({𝒱' : Set (Bundled.{max u w} L.Structure) | IsEquationalVariety 𝒱' ∧ 𝒱' ⊆ 𝒱}) =
        2 ^ ℵ₀ := by
  have heq : {𝒱' : Set (Bundled.{max u w} L.Structure) | IsEquationalVariety 𝒱' ∧ 𝒱' ⊆ 𝒱} =
      VarietyInterval (trivialVariety.{u, v, max u w} L) 𝒱 := by
    ext 𝒱'
    simp only [Set.mem_ofPred_eq, VarietyInterval_def]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, trivialVariety_subset_of_isEquationalVariety h1, h2⟩,
      fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact variety_interval_card_dichotomy (isEquationalVariety_trivialVariety L) h𝒱

end GodelCoding

end Papers.arxiv_2603_27203
