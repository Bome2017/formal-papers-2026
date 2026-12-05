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

public import Papers.arxiv_2603_27203.ContinuumChainCompleteness

/-!
# Order Isomorphism of Extensions of `jmtTheory` and Absence of Independent Systems

Completes the formalization of Remark 3.5 of Aguilera, Bezhanishvili,
and Takahashi (*The Cardinalities of Intervals of Equational Theories and Logics*,
`arXiv:2603.27203v2`):

- `eq_eqTheoryOfClass_downChain`, `eq_finEquationalTheory_downChain`: every equational extension
  `Θ : EqTheoryExt jmtTheory` coincides with `eqTheoryOfClass {downChainAlg (lowerOfTheory Θ)}`.
- `extJmtTheoryOrderIso`: order isomorphism between `EqTheoryExt jmtTheory` and `LowerSet RatUnit`.
- `mk_ext_jmtTheory_eq_continuum`, `jmtTheory_principal_extensions_comparable`, and
  `not_exists_independentSystem_jmtTheory`: `jmtTheory` has `2 ^ ℵ₀` extensions, all principal
  extensions are comparable, and `jmtTheory` admits no independent system.
-/

public section

open FirstOrder FirstOrder.Language Cardinal CategoryTheory

namespace Papers.arxiv_2603_27203

section ChainExtensions

attribute [local instance] downChainStruct

private lemma term_subst_joinTerms {m n : ℕ} (σ : Fin m → JmtLang.Term (Fin n)) :
    ∀ l : List (JmtLang.Term (Fin m)),
      (joinTerms l).subst σ = joinTerms (l.map fun t ↦ t.subst σ)
  | [] => by rw [joinTerms_nil, jmtZero_def, subst_func_zero, List.map_nil, joinTerms_nil]
  | t :: ts => by
    rw [joinTerms_cons, jmtJoin_def, subst_func_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, term_subst_joinTerms σ ts, List.map_cons, joinTerms_cons]

private lemma derives_termOfCoeff_subst {D : LowerSet RatUnit} {Θ : Set JmtLang.FinEquation}
    (hbase : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ Θ) {n : ℕ}
    (v : Fin n → DownChain D) (j : Fin n) (a : WithBot RatUnit) :
    @Derives JmtLang Θ (Fin 1)
      ((termOfCoeff j a).subst fun k ↦ termOfCoeff 0 (liftDownChain (v k)))
      (termOfCoeff 0 (lukMul a (liftDownChain (v j)))) := by
  cases a using WithBot.recBotCoe with
  | bot =>
    rw [termOfCoeff_bot, jmtZero_def, subst_func_zero, lukMul_bot_left]
    exact Derives.refl _
  | coe q =>
    rw [termOfCoeff_coe, jmtMul_def, subst_func_one, Matrix.cons_val_zero, subst_var]
    exact derives_mul_termOfCoeff hbase q 0 (liftDownChain (v j))

private lemma derives_joinTerms_termOfCoeff_zero {Θ : Set JmtLang.FinEquation}
    (hbase : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ Θ) :
    ∀ L : List (WithBot RatUnit),
      @Derives JmtLang Θ (Fin 1)
        (joinTerms (L.map (termOfCoeff (0 : Fin 1))))
        (termOfCoeff (0 : Fin 1) (L.foldr max ⊥))
  | [] => Derives.refl _
  | a :: rest => by
    simp only [List.map_cons, joinTerms_cons, List.foldr_cons]
    have hcongr : @Derives JmtLang Θ (Fin 1)
        (jmtJoin (termOfCoeff 0 a) (joinTerms (rest.map (termOfCoeff 0))))
        (jmtJoin (termOfCoeff 0 a) (termOfCoeff 0 (rest.foldr max ⊥))) :=
      Derives.func (L := JmtLang) JmtSym.join fun
        | 0 => Derives.refl _
        | 1 => derives_joinTerms_termOfCoeff_zero hbase rest
    exact hcongr.trans (derives_join_termOfCoeff hbase 0 a (rest.foldr max ⊥))

private lemma derives_termOfVec_subst {D : LowerSet RatUnit} {Θ : Set JmtLang.FinEquation}
    (hbase : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ Θ) {n : ℕ}
    (v : Fin n → DownChain D) (w : Fin n → WithBot RatUnit) :
    @Derives JmtLang Θ (Fin 1)
      ((termOfVec w).subst fun k ↦ termOfCoeff 0 (liftDownChain (v k)))
      (termOfCoeff (0 : Fin 1)
        ((List.finRange n).foldr
          (fun j acc ↦ max (lukMul (w j) (liftDownChain (v j))) acc) ⊥)) := by
  let σ : Fin n → JmtLang.Term (Fin 1) := fun k ↦ termOfCoeff 0 (liftDownChain (v k))
  rw [termOfVec_def, term_subst_joinTerms, List.map_map]
  have hcongr : @Derives JmtLang Θ (Fin 1)
      (joinTerms ((List.finRange n).map fun j ↦ (termOfCoeff j (w j)).subst σ))
      (joinTerms ((List.finRange n).map fun j ↦
        termOfCoeff 0 (lukMul (w j) (liftDownChain (v j))))) :=
    derives_joinTerms_map_congr (List.finRange n) fun j _ ↦
      derives_termOfCoeff_subst hbase v j (w j)
  refine hcongr.trans ?_
  have hmap :
      ((List.finRange n).map fun j ↦
          termOfCoeff (0 : Fin 1) (lukMul (w j) (liftDownChain (v j)))) =
        ((List.finRange n).map fun j ↦
          lukMul (w j) (liftDownChain (v j))).map (termOfCoeff (0 : Fin 1)) := by
    rw [List.map_map]
    rfl
  rw [hmap]
  have hfold := derives_joinTerms_termOfCoeff_zero hbase
    ((List.finRange n).map fun j ↦ lukMul (w j) (liftDownChain (v j)))
  rwa [List.foldr_map] at hfold

private lemma projDownChain_foldr_max (D : LowerSet RatUnit) {α : Type*}
    (g : α → WithBot RatUnit) :
    ∀ L : List α,
      projDownChain D (L.foldr (fun x acc ↦ max (g x) acc) ⊥) =
        L.foldr (fun x acc ↦ max (projDownChain D (g x)) acc) ⊥
  | [] => projDownChain_bot D
  | a :: rest => by
    simp only [List.foldr_cons, projDownChain_max, projDownChain_foldr_max D g rest]

private lemma mulZeroEq_mem_of_mul_eq_mul_lt (Θ : EqTheoryExt jmtTheory)
    {p r : RatUnit} (hpr : p < r)
    (hder : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
      (jmtMul r (Term.var 0)) (jmtMul p (Term.var 0))) :
    mulZeroEq r ∈ Θ.val := by
  have hbase : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ (Θ.val : Set JmtLang.FinEquation) :=
    fun _ h ↦ Θ.le_val (by rw [jmtTheory_def]; exact EqTheory.subset_closure _ h)
  let δ : ℚ := r.1 - p.1
  have hδ_pos : 0 < δ := sub_pos.mpr hpr
  have hs_nonneg : 0 ≤ 1 - δ := by dsimp only [δ]; linarith [r.2.2, p.2.1]
  have hs_le_one : 1 - δ ≤ 1 := by linarith
  let s : RatUnit := ⟨1 - δ, hs_nonneg, hs_le_one⟩
  let seq : ℕ → WithBot RatUnit :=
    Nat.rec (r : WithBot RatUnit) fun _ prev ↦ lukMul (s : WithBot RatUnit) prev
  have hseq1 : seq 1 = (p : WithBot RatUnit) := by
    change lukMul (s : WithBot RatUnit) (r : WithBot RatUnit) = (p : WithBot RatUnit)
    have hsr : 1 ≤ s.1 + r.1 := by dsimp only [s, δ]; linarith [p.2.1]
    rw [lukMul_coe_coe, dite_eq_left hsr, WithBot.coe_eq_coe]
    apply Subtype.ext
    change s.1 + r.1 - 1 = p.1
    dsimp only [s, δ]
    ring
  have hder_step : ∀ k : ℕ,
      @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
        (termOfCoeff 0 (seq k)) (termOfCoeff 0 (seq (k + 1))) := by
    intro k
    induction k with
    | zero =>
      change @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
        (termOfCoeff 0 (seq 0)) (termOfCoeff 0 (seq 1))
      rw [hseq1]
      exact hder
    | succ k ih =>
      have hmul : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
          (jmtMul s (termOfCoeff 0 (seq k))) (jmtMul s (termOfCoeff 0 (seq (k + 1)))) :=
        Derives.func (L := JmtLang) (JmtSym.mul s) fun
          | 0 => ih
      have h1 := derives_mul_termOfCoeff hbase s (0 : Fin 1) (seq k)
      have h2 := derives_mul_termOfCoeff hbase s (0 : Fin 1) (seq (k + 1))
      exact h1.symm.trans (hmul.trans h2)
  have hder_all : ∀ k : ℕ,
      @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
        (termOfCoeff 0 (seq 0)) (termOfCoeff 0 (seq k)) := by
    intro k
    induction k with
    | zero => exact Derives.refl _
    | succ k ih => exact ih.trans (hder_step k)
  have hseq_form : ∀ k : ℕ,
      seq k = ⊥ ∨ ∃ q : RatUnit, seq k = (q : WithBot RatUnit) ∧ q.1 = r.1 - (k : ℚ) * δ := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨r, rfl, by simp⟩
    | succ k ih =>
      rcases ih with hbot | ⟨q, hq, hqval⟩
      · left
        change lukMul (s : WithBot RatUnit) (seq k) = ⊥
        rw [hbot, lukMul_bot_right]
      · have hstep : seq (k + 1) = lukMul (s : WithBot RatUnit) (q : WithBot RatUnit) := by
          change lukMul (s : WithBot RatUnit) (seq k) = _
          rw [hq]
        by_cases hsq : 1 ≤ s.1 + q.1
        · right
          refine ⟨lukSubOne hsq, ?_, ?_⟩
          · rw [hstep, lukMul_coe_coe]
            exact dite_eq_left hsq
          · rw [lukSubOne_def]
            change s.1 + q.1 - 1 = r.1 - ((k + 1 : ℕ) : ℚ) * δ
            push_cast
            dsimp only [s]
            linarith
        · left
          rw [hstep, lukMul_coe_coe]
          exact dite_eq_right hsq
  obtain ⟨k, hk⟩ := exists_nat_gt (r.1 / δ)
  have hrk : r.1 < (k : ℚ) * δ := (div_lt_iff₀ hδ_pos).mp hk
  have hseqk_bot : seq k = ⊥ := by
    rcases hseq_form k with hbot | ⟨q, _, hqval⟩
    · exact hbot
    · exfalso; linarith [q.2.1]
  have hfinal : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
      (jmtMul r (Term.var 0)) jmtZero := by
    have h := hder_all k
    rw [hseqk_bot, termOfCoeff_bot] at h
    exact h
  exact Θ.val.derives_mem hfinal

/-- Every equational extension `Θ : EqTheoryExt jmtTheory` coincides with `eqTheoryOfClass` of
`{downChainAlg (lowerOfTheory Θ)}`. -/
theorem eq_eqTheoryOfClass_downChain (Θ : EqTheoryExt jmtTheory) :
    Θ.val = eqTheoryOfClass {downChainAlg (lowerOfTheory Θ)} := by
  set D := lowerOfTheory Θ
  have hbase : {e : JmtLang.FinEquation | JmtAxiom e} ⊆ (Θ.val : Set JmtLang.FinEquation) :=
    fun _ h ↦ Θ.le_val (by rw [jmtTheory_def]; exact EqTheory.subset_closure _ h)
  have hax_sub : EqTheory.closure (axiomsWithLower D) ≤ Θ.val := by
    rw [EqTheory.closure_le]
    rintro _ (hax | ⟨q, hq, rfl⟩)
    · exact hbase hax
    · exact (mem_lowerOfTheory_iff Θ q).mp hq
  have hax0_sub : axiomsWithLower D ⊆ (Θ.val : Set JmtLang.FinEquation) :=
    (EqTheory.subset_closure _).trans (SetLike.coe_subset_coe.mpr hax_sub)
  refine le_antisymm ?_ ?_
  · rintro ⟨n, s, t⟩ hst
    rw [mem_eqTheoryOfClass, mem_finEquationalTheory_iff]
    intro M hM
    rcases Set.mem_singleton_iff.mp hM with rfl
    dsimp only
    suffices hmod : @SatisfiesEquation JmtLang (DownChain D) (downChainStruct D) (Fin n) s t from
      hmod
    rw [satisfiesEquation_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨v, hne⟩ := hnot
    suffices hlt : ∀ {s' t' : JmtLang.Term (Fin n)}, ⟨n, s', t'⟩ ∈ Θ.val →
        @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v t' <
          @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v s' → False by
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hlt (Θ.val.derives_mem (Derives.of_mem_self hst).symm) h1
      · exact hlt hst h2
    intro s' t' hst' hlt
    have hsound : ∀ e ∈ axiomsWithLower D,
        @SatisfiesEquation JmtLang (DownChain D) (downChainStruct D) (Fin e.1) e.2.1 e.2.2 :=
      fun _ he ↦ downChainStruct_models_axiomsWithLower D he
    have hns := derives_normVec D s'
    have hnt := derives_normVec D t'
    have hder_norm : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin n)
        (termOfVec (normVec D s')) (termOfVec (normVec D t')) :=
      (hns.mono hax0_sub).symm.trans ((derives_of_mem_eq hst').trans (hnt.mono hax0_sub))
    let c₁ : WithBot RatUnit := (List.finRange n).foldr
      (fun j acc ↦ max (lukMul (normVec D s' j) (liftDownChain (v j))) acc) ⊥
    let c₂ : WithBot RatUnit := (List.finRange n).foldr
      (fun j acc ↦ max (lukMul (normVec D t' j) (liftDownChain (v j))) acc) ⊥
    have hreal_c : ∀ u : JmtLang.Term (Fin n),
        @Term.realize JmtLang (DownChain D) (downChainStruct D) (Fin n) v
          (termOfVec (normVec D u)) =
        projDownChain D ((List.finRange n).foldr
          (fun j acc ↦ max (lukMul (normVec D u j) (liftDownChain (v j))) acc) ⊥) := by
      intro u
      rw [termOfVec_def, realize_joinTerms, List.foldr_map, projDownChain_foldr_max]
      congr 1
      funext j acc
      rw [realize_termOfCoeff]
    have hproj_lt : projDownChain D c₂ < projDownChain D c₁ := by
      rw [← hreal_c t', ← hreal_c s',
        ← satisfiesEquation_iff.mp (hns.sound hsound) v,
        ← satisfiesEquation_iff.mp (hnt.sound hsound) v]
      exact hlt
    have hc₂_lt_c₁ : c₂ < c₁ := lt_of_not_ge fun hle ↦
      not_lt_of_ge (projDownChain_mono D hle) hproj_lt
    cases hc₁ : c₁ using WithBot.recBotCoe with
    | bot =>
      rw [hc₁, projDownChain_bot] at hproj_lt
      exact not_lt_of_ge bot_le hproj_lt
    | coe r =>
      have hr : r ∉ D := by
        intro hrD
        rw [hc₁, projDownChain_coe_mem hrD] at hproj_lt
        exact not_lt_of_ge bot_le hproj_lt
      let σ : Fin n → JmtLang.Term (Fin 1) := fun k ↦ termOfCoeff 0 (liftDownChain (v k))
      have hsub_s' := derives_termOfVec_subst hbase v (normVec D s')
      have hsub_t' := derives_termOfVec_subst hbase v (normVec D t')
      have hder_c : @Derives JmtLang (Θ.val : Set JmtLang.FinEquation) (Fin 1)
          (termOfCoeff 0 c₁) (termOfCoeff 0 c₂) :=
        hsub_s'.symm.trans ((hder_norm.subst σ).trans hsub_t')
      rw [hc₁] at hder_c hc₂_lt_c₁
      cases hc₂ : c₂ using WithBot.recBotCoe with
      | bot =>
        rw [hc₂, termOfCoeff_coe, termOfCoeff_bot] at hder_c
        exact hr ((mem_lowerOfTheory_iff Θ r).mpr (Θ.val.derives_mem hder_c))
      | coe p =>
        rw [hc₂, termOfCoeff_coe, termOfCoeff_coe] at hder_c
        have hpr : p < r := WithBot.coe_lt_coe.mp (hc₂ ▸ hc₂_lt_c₁)
        exact hr ((mem_lowerOfTheory_iff Θ r).mpr (mulZeroEq_mem_of_mul_eq_mul_lt Θ hpr hder_c))
  · rw [eqTheoryOfClass_downChain_eq]
    exact hax_sub

/-- Every equational extension `Θ : EqTheoryExt jmtTheory` coincides at set level with
`finEquationalTheory {downChainAlg (lowerOfTheory Θ)}`. -/
theorem eq_finEquationalTheory_downChain (Θ : EqTheoryExt jmtTheory) :
    (Θ.val : Set JmtLang.FinEquation) =
      finEquationalTheory.{0} {downChainAlg (lowerOfTheory Θ)} := by
  rw [← coe_eqTheoryOfClass, eq_eqTheoryOfClass_downChain Θ]

/-- Recovering the lower set `D` from the finite-variable equational theory of `downChainAlg D`. -/
lemma lowerOfTheory_finEquationalTheory_downChain (D : LowerSet RatUnit) :
    lowerOfTheory ⟨eqTheoryOfClass {downChainAlg D}, by
      rw [eqTheoryOfClass_downChain_eq, jmtTheory_def]
      exact EqTheory.closure_mono fun _ h ↦ Or.inl h⟩ = D := by
  apply LowerSet.ext
  ext q
  change q ∈ lowerOfTheory _ ↔ q ∈ D
  rw [mem_lowerOfTheory_iff, mem_eqTheoryOfClass, mem_finEquationalTheory_iff]
  simp only [downChainAlg_def, Set.mem_singleton_iff, forall_eq, satisfiesEquation_iff,
    mulZeroEq_def, jmtMul_def, jmtZero_def, Term.realize, downChainStruct_funMap_mul,
    downChainStruct_funMap_zero, Matrix.cons_val_zero]
  refine ⟨fun h ↦ ?_, fun hq _ ↦ downMul_of_mem hq _⟩
  by_contra hq
  have h1not : ratUnitOne ∉ D := fun h1D ↦
    hq (D.lower (Subtype.mk_le_mk.mpr q.2.2) h1D)
  have h0 := h fun _ ↦ (⟨ratUnitOne, h1not⟩ : {x : RatUnit // x ∉ D})
  have hmul : downMul D q (⟨ratUnitOne, h1not⟩ : {x : RatUnit // x ∉ D}) =
      (⟨q, hq⟩ : {x : RatUnit // x ∉ D}) := by
    rw [downMul_def, liftDownChain_coe, lukMul_one_right, projDownChain_coe_notMem hq]
  rw [hmul] at h0
  exact nomatch h0

/-- Order isomorphism between the lattice of equational extensions `EqTheoryExt jmtTheory` and
`LowerSet RatUnit`. -/
noncomputable def extJmtTheoryOrderIso : EqTheoryExt jmtTheory ≃o LowerSet RatUnit where
  toFun Θ := lowerOfTheory Θ
  invFun D := ⟨eqTheoryOfClass {downChainAlg D}, by
    rw [eqTheoryOfClass_downChain_eq, jmtTheory_def]
    exact EqTheory.closure_mono fun _ h ↦ Or.inl h⟩
  left_inv Θ := EqTheoryExt.ext (eq_eqTheoryOfClass_downChain Θ).symm
  right_inv D := lowerOfTheory_finEquationalTheory_downChain D
  map_rel_iff' {Θ₁ Θ₂} := by
    refine ⟨fun hle ↦ ?_, fun hsub q hq ↦
      (mem_lowerOfTheory_iff Θ₂ q).mpr (hsub ((mem_lowerOfTheory_iff Θ₁ q).mp hq))⟩
    rw [EqTheoryExt.le_iff, eq_eqTheoryOfClass_downChain Θ₁, eq_eqTheoryOfClass_downChain Θ₂,
      eqTheoryOfClass_downChain_eq, eqTheoryOfClass_downChain_eq]
    exact EqTheory.closure_mono (Set.union_subset_union_right _ (Set.image_mono hle))

/-- `jmtTheory` has `2 ^ ℵ₀` many equational extensions. -/
theorem mk_ext_jmtTheory_eq_continuum : #(EqTheoryExt jmtTheory) = 2 ^ ℵ₀ := by
  rw [Cardinal.eq.mpr ⟨extJmtTheoryOrderIso.toEquiv⟩, mk_lowerSet_ratUnit_eq_continuum]

/-- Any two principal extensions of `jmtTheory` are comparable under inclusion. -/
theorem jmtTheory_principal_extensions_comparable (e₁ e₂ : JmtLang.FinEquation) :
    jmtTheory ⊔ EqTheory.closure {e₁} ≤ jmtTheory ⊔ EqTheory.closure {e₂} ∨
      jmtTheory ⊔ EqTheory.closure {e₂} ≤ jmtTheory ⊔ EqTheory.closure {e₁} := by
  let Θ₁ : EqTheoryExt jmtTheory := ⟨jmtTheory ⊔ EqTheory.closure {e₁}, le_sup_left⟩
  let Θ₂ : EqTheoryExt jmtTheory := ⟨jmtTheory ⊔ EqTheory.closure {e₂}, le_sup_left⟩
  rcases lowerSet_ratUnit_le_total (extJmtTheoryOrderIso Θ₁) (extJmtTheoryOrderIso Θ₂) with
    h12 | h21
  · exact Or.inl (extJmtTheoryOrderIso.map_rel_iff.mp h12)
  · exact Or.inr (extJmtTheoryOrderIso.map_rel_iff.mp h21)

private lemma closure_union_pair_eq {e₁ e₂ : JmtLang.FinEquation}
    (hmem : e₂ ∈ EqTheory.closure ((jmtTheory : Set JmtLang.FinEquation) ∪ {e₁})) :
    EqTheory.closure ((jmtTheory : Set JmtLang.FinEquation) ∪ {e₂, e₁}) =
      EqTheory.closure ((jmtTheory : Set JmtLang.FinEquation) ∪ {e₁}) := by
  apply le_antisymm
  · rw [EqTheory.closure_le]
    rintro x (hx0 | hx12)
    · exact EqTheory.subset_closure _ (Or.inl hx0)
    · rcases Set.mem_insert_iff.mp hx12 with rfl | h1'
      · exact hmem
      · rw [Set.mem_singleton_iff.mp h1']
        exact EqTheory.subset_closure _ (Or.inr (Set.mem_singleton e₁))
  · exact EqTheory.closure_mono (Set.union_subset_union_right _ (Set.subset_insert _ _))

/-- `jmtTheory` admits no independent system of extensions. -/
theorem not_exists_independentSystem_jmtTheory :
    ¬ ∃ Ψ : Set JmtLang.FinEquation, IsIndependentSystem jmtTheory Ψ := by
  rintro ⟨Ψ, hind⟩
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := hind.1.nontrivial
  have h1 : ({e₁} : Set JmtLang.FinEquation) ⊆ Ψ := Set.singleton_subset_iff.mpr he₁
  have h2 : ({e₂} : Set JmtLang.FinEquation) ⊆ Ψ := Set.singleton_subset_iff.mpr he₂
  rcases jmtTheory_principal_extensions_comparable e₁ e₂ with h12 | h21
  · rw [sup_closure_eq_closure_union, sup_closure_eq_closure_union] at h12
    have hmem1 : e₁ ∈ EqTheory.closure ((jmtTheory : Set JmtLang.FinEquation) ∪ {e₂}) :=
      h12 (EqTheory.subset_closure _ (Or.inr (Set.mem_singleton e₁)))
    have heq_sets : ({e₁, e₂} : Set JmtLang.FinEquation) = {e₂} :=
      hind.2 (Set.insert_subset he₁ h2) h2 (closure_union_pair_eq hmem1)
    have he₁_in : e₁ ∈ ({e₂} : Set JmtLang.FinEquation) := heq_sets ▸ Set.mem_insert e₁ {e₂}
    exact hne (Set.mem_singleton_iff.mp he₁_in)
  · rw [sup_closure_eq_closure_union, sup_closure_eq_closure_union] at h21
    have hmem2 : e₂ ∈ EqTheory.closure ((jmtTheory : Set JmtLang.FinEquation) ∪ {e₁}) :=
      h21 (EqTheory.subset_closure _ (Or.inr (Set.mem_singleton e₂)))
    have heq_sets : ({e₂, e₁} : Set JmtLang.FinEquation) = {e₁} :=
      hind.2 (Set.insert_subset he₂ h1) h1 (closure_union_pair_eq hmem2)
    have he₂_in : e₂ ∈ ({e₁} : Set JmtLang.FinEquation) := heq_sets ▸ Set.mem_insert e₂ {e₁}
    exact hne (Set.mem_singleton_iff.mp he₂_in).symm

end ChainExtensions

end Papers.arxiv_2603_27203
