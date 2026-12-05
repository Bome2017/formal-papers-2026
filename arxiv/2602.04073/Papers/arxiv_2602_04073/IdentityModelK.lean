module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073 (v1),
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_04073.IdQuantifierElim

/-!
# Ordering Model $\mathcal{K}$ with Identity ($\mathcal{L}_=$)

Formalizes Section 5.1 of Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`), proving Claims 10–12
(disjunctive normal form with identity and exact cardinality, boundary reduction, and validity
of $\mathsf{CEM}$ over $\mathcal{K}$ in $\mathcal{L}_=$), soundness of
$\mathsf{QC2}_{=,\Box\mathrm{BF}}$ in $\mathcal{K}$, $\mathsf{QC2}_{=,\Box\mathrm{BF}} \nvdash
\neg\mathsf{DS}$, and the 1-world refutations $\mathsf{QC2} \nvdash \mathsf{DS}$ and
$\mathsf{QC2_=} \nvdash \mathsf{DS}$.

## Main declarations

* `Papers.arxiv_2602_04073.IsModelKIdDNFDisjunct`, `modelK_new_into_dnf`,
  `IsModelKIdBoundaryDisjunct`, `modelK_new_boundary`, `modelK_valid_cem_withEq`: Claims 10–12.
* `Papers.arxiv_2602_04073.modelK_valid_qc2EqModalBF`, `not_qc2EqModalBFProves_neg_dsFormula`,
  `not_qc2Proves_dsFormula`, `not_qc2EqProves_dsFormula`: Proposition 5 and $\mathsf{DS}$
  refutation.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 1310–1407 (`\label{new-counter-model}`, Claims 10–12).
-/

public section

namespace Papers.arxiv_2602_04073

/-- Permitted disjunct shapes for repaired Claim 10 (`\label{new-into-dnf}`, `main.tex`
lines 1352–1362): identity/non-identity conjuncts conjoined with optional exact/non-exact counting
literals and one of the 5 monadic shapes. -/
def IsModelKIdDNFDisjunct (d : Formula .withEq) : Prop :=
  ∃ (eqs neqs : List (ℕ × ℕ)) (posCards negCards : List ℕ) (core : Formula .base),
    (∀ m ∈ posCards, 1 ≤ m) ∧ (∀ m ∈ negCards, 1 ≤ m) ∧ IsModelKDNFDisjunct core ∧
    d = (Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
      ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and
        ((Formula.conjList (posCards.map fun m ↦ Formula.existsEqCard m 0 (.neg (.predF 0)))).and
          ((Formula.conjList (negCards.map fun m ↦
              .neg (Formula.existsEqCard m 0 (.neg (.predF 0))))).and
            core.embedBase)))

theorem isModelKIdDNFDisjunct_def (d : Formula .withEq) :
    IsModelKIdDNFDisjunct d =
      (∃ (eqs neqs : List (ℕ × ℕ)) (posCards negCards : List ℕ) (core : Formula .base),
        (∀ m ∈ posCards, 1 ≤ m) ∧ (∀ m ∈ negCards, 1 ≤ m) ∧ IsModelKDNFDisjunct core ∧
        d = (Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
          ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and
            ((Formula.conjList
                (posCards.map fun m ↦ Formula.existsEqCard m 0 (.neg (.predF 0)))).and
              ((Formula.conjList (negCards.map fun m ↦
                  .neg (Formula.existsEqCard m 0 (.neg (.predF 0))))).and
                core.embedBase)))) := by rfl

/-- Permitted boundary disjunct shapes for Claim 11 (`\label{new-boundary}`, `main.tex`
lines 1374–1383). -/
def IsModelKIdBoundaryDisjunct (g : VarAssignment NegInt) (d : Formula .withEq) : Prop :=
  ∃ (eqs neqs : List (ℕ × ℕ)) (b : Formula .base), IsModelKBoundaryDisjunct g b ∧
    d = (Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
      ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and b.embedBase)

theorem isModelKIdBoundaryDisjunct_def (g : VarAssignment NegInt) (d : Formula .withEq) :
    IsModelKIdBoundaryDisjunct g d =
      (∃ (eqs neqs : List (ℕ × ℕ)) (b : Formula .base), IsModelKBoundaryDisjunct g b ∧
        d = (Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
          ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and b.embedBase)) := by rfl

private def idCoreToDNF : List ℕ → List ℕ → Formula .base
  | [], [] => (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0)))
  | [], y :: ys =>
      (Formula.conjList ((y :: ys).map fun u ↦ .neg (.predF u))).and (.ex 0 (.predF 0))
  | x :: xs, [] => (Formula.conjList ((x :: xs).map Formula.predF)).and (.ex 0 (.neg (.predF 0)))
  | x :: xs, y :: ys =>
      (Formula.conjList ((x :: xs).map Formula.predF)).and
        (Formula.conjList ((y :: ys).map fun u ↦ .neg (.predF u)))

private theorem isModelKDNFDisjunct_idCoreToDNF (pos neg : List ℕ) :
    IsModelKDNFDisjunct (idCoreToDNF pos neg) := by
  rcases pos with _ | ⟨x, xs⟩ <;> rcases neg with _ | ⟨y, ys⟩ <;>
    rw [isModelKDNFDisjunct_def]
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl ⟨y :: ys, rfl⟩))
  · exact Or.inr (Or.inl ⟨x :: xs, by simp, rfl⟩)
  · exact Or.inl ⟨x :: xs, y :: ys, by simp, rfl⟩

private theorem satisfies_idCoreToDNF_iff (pos neg : List ℕ) (w : ModelKWorld)
    (g : VarAssignment NegInt) :
    modelK.Satisfies w g (idCoreToDNF pos neg) ↔
      ∃ k : NegInt, k ≠ negOne ∧ w = (k : WithBot NegInt) ∧
        (∀ x ∈ pos, g x ≤ k) ∧ (∀ y ∈ neg, ¬ g y ≤ k) := by
  cases w using WithBot.recBotCoe with
  | bot => rcases pos with _ | ⟨x, xs⟩ <;> rcases neg with _ | ⟨y, ys⟩ <;> simp [idCoreToDNF]
  | coe k =>
      rcases pos with _ | ⟨x, xs⟩ <;> rcases neg with _ | ⟨y, ys⟩ <;> dsimp [idCoreToDNF] <;>
        simp only [OrderModel.satisfies_and, modelK_satisfies_conjList_iff, List.mem_map,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OrderModel.satisfies_neg,
          modelK_satisfies_predF_coe, modelK_satisfies_ex_predF_iff,
          modelK_satisfies_ex_neg_predF_iff, ne_eq, WithBot.coe_ne_bot, not_false_eq_true,
          WithBot.coe_inj, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, and_true]
      · exact ⟨fun hk ↦ ⟨k, hk, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩
      · exact ⟨fun h ↦ ⟨k, fun hk ↦ h y List.mem_cons_self (hk ▸ le_negOne _), rfl, h⟩,
          fun ⟨_, _, heq, h⟩ ↦ heq ▸ h⟩
      · exact ⟨fun ⟨hp, hk⟩ ↦ ⟨k, hk, rfl, hp⟩, fun ⟨_, hk, heq, hp⟩ ↦ ⟨heq ▸ hp, heq ▸ hk⟩⟩
      · exact ⟨fun h ↦ ⟨k, fun hk ↦ h.2 y List.mem_cons_self (hk ▸ le_negOne _), rfl, h⟩,
          fun ⟨_, _, heq, h⟩ ↦ heq ▸ h⟩

private def idClauseWrap (eqs neqs : List (ℕ × ℕ)) (posCards negCards : List ℕ)
    (core : Formula .base) : Formula .withEq :=
  (Formula.conjList (eqs.map fun p ↦ .eqPred p.1 p.2)).and
    ((Formula.conjList (neqs.map fun p ↦ .neg (.eqPred p.1 p.2))).and
      ((Formula.conjList (posCards.map fun m ↦ Formula.existsEqCard m 0 (.neg (.predF 0)))).and
        ((Formula.conjList (negCards.map fun m ↦
            .neg (Formula.existsEqCard m 0 (.neg (.predF 0))))).and
          core.embedBase)))

private theorem satisfies_idClauseWrap_iff (eqs neqs : List (ℕ × ℕ)) (posCards negCards : List ℕ)
    (hpos : ∀ m ∈ posCards, 1 ≤ m) (hneg : ∀ m ∈ negCards, 1 ≤ m) (core : Formula .base)
    (w : ModelKWorld) (g : VarAssignment NegInt) :
    modelK.Satisfies w g (idClauseWrap eqs neqs posCards negCards core) ↔
      (∀ p ∈ eqs, g p.1 = g p.2) ∧ (∀ p ∈ neqs, g p.1 ≠ g p.2) ∧
        (∀ m ∈ posCards, w = (ofNatNeg m : WithBot NegInt)) ∧
        (∀ m ∈ negCards, w ≠ (ofNatNeg m : WithBot NegInt)) ∧
        modelK.Satisfies w g core := by
  simp only [idClauseWrap, OrderModel.satisfies_and, modelK_satisfies_conjList_iff,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    OrderModel.satisfies_eqPred, OrderModel.satisfies_neg, OrderModel.satisfies_embedBase]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · exact ⟨fun h m hm ↦ (modelK_satisfies_existsEqCard_neg_predF_iff (hpos m hm) w g).mp (h m hm),
      fun h m hm ↦ (modelK_satisfies_existsEqCard_neg_predF_iff (hpos m hm) w g).mpr (h m hm)⟩
  · exact ⟨fun h m hm heq ↦ h m hm
        ((modelK_satisfies_existsEqCard_neg_predF_iff (hneg m hm) w g).mpr heq),
      fun h m hm hs ↦ h m hm
        ((modelK_satisfies_existsEqCard_neg_predF_iff (hneg m hm) w g).mp hs)⟩

/-- **Claim 10** (`\label{new-into-dnf}`, `main.tex` lines 1352–1362, repaired): if
$\mathcal{K}, -\infty, g \nVdash \phi$, then $\phi$ is $\mathcal{K}$-equivalent under `g` to a
disjunction of `IsModelKIdDNFDisjunct` formulas. -/
theorem modelK_new_into_dnf {φ : Formula .withEq} {g : VarAssignment NegInt}
    (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) :
    ∃ ds : List (Formula .withEq), (∀ d ∈ ds, IsModelKIdDNFDisjunct d) ∧
      modelK.truthSet φ g = modelK.truthSet (Formula.disjList ds) g := by
  rcases modelK_exists_wouldFree_eq_truthSet_withEq hφ with ⟨ψ, hψwf, hts⟩
  let nf := IdNF.ofWouldFree ψ
  have hnf_all : nf.AllPos := IdNF.allPos_ofWouldFree ψ
  have hcPos : ∀ c ∈ nf.midCs, ∀ m ∈ c.posCards, 1 ≤ m := fun c hc ↦
    ((IdClause.allPos_def c).mp (((IdNF.allPos_def _).mp hnf_all).2.2 c hc)).1
  have hcNeg : ∀ c ∈ nf.midCs, ∀ m ∈ c.negCards, 1 ≤ m := fun c hc ↦
    ((IdClause.allPos_def c).mp (((IdNF.allPos_def _).mp hnf_all).2.2 c hc)).2
  have hbot : ¬ ∃ c ∈ nf.botCs, c.evalIds g := by
    have hψbot : ¬ modelK.Satisfies (⊥ : ModelKWorld) g ψ := fun h ↦
      hφ ((OrderModel.mem_truthSet_iff modelK).mp
        (hts.symm ▸ (OrderModel.mem_truthSet_iff modelK).mpr h))
    simpa [IdNF.eval_bot] using (IdNF.eval_ofWouldFree hψwf (⊥ : ModelKWorld) g).not.mp hψbot
  let topDs := nf.topCs.map fun c ↦ idClauseWrap c.eqs c.neqs [] [] (Formula.all 0 (.predF 0))
  let midDs := nf.midCs.map fun c ↦
    idClauseWrap c.eqs c.neqs c.posCards c.negCards (idCoreToDNF c.posF c.negF)
  refine ⟨topDs ++ midDs, fun d hd ↦ ?_, hts.trans ?_⟩
  · rw [isModelKIdDNFDisjunct_def]
    rcases List.mem_append.mp hd with hd' | hd'
    · rcases List.mem_map.mp hd' with ⟨c, _, rfl⟩
      exact ⟨c.eqs, c.neqs, [], [], Formula.all 0 (.predF 0),
        by simp, by simp, (isModelKDNFDisjunct_def _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        rfl⟩
    · rcases List.mem_map.mp hd' with ⟨c, hc, rfl⟩
      exact ⟨c.eqs, c.neqs, c.posCards, c.negCards, idCoreToDNF c.posF c.negF,
        hcPos c hc, hcNeg c hc, isModelKDNFDisjunct_idCoreToDNF _ _, rfl⟩
  · ext w; rw [OrderModel.mem_truthSet_iff, OrderModel.mem_truthSet_iff,
      IdNF.eval_ofWouldFree hψwf, modelK_satisfies_disjList_iff]
    simp only [List.mem_append, List.mem_map, topDs, midDs]
    cases w using WithBot.recBotCoe with
    | bot =>
        rw [IdNF.eval_bot]
        refine iff_of_false hbot ?_
        rintro ⟨d, (⟨c, _, rfl⟩ | ⟨c, hc, rfl⟩), hsat⟩
        · rw [satisfies_idClauseWrap_iff _ _ _ _ (by simp) (by simp)] at hsat
          exact WithBot.bot_ne_coe ((modelK_satisfies_all_predF_iff ⊥ g 0).mp hsat.2.2.2.2)
        · rw [satisfies_idClauseWrap_iff _ _ _ _ (hcPos c hc) (hcNeg c hc),
            satisfies_idCoreToDNF_iff] at hsat
          rcases hsat.2.2.2.2 with ⟨k, _, hbotk, _⟩
          exact WithBot.bot_ne_coe hbotk
    | coe k =>
        rw [IdNF.eval_coe]; split_ifs with hk
        · subst hk; constructor
          · rintro ⟨c, hc, hid⟩
            rw [IdClause.evalIds_def] at hid
            refine ⟨_, Or.inl ⟨c, hc, rfl⟩, ?_⟩
            rw [satisfies_idClauseWrap_iff _ _ _ _ (by simp) (by simp),
              modelK_satisfies_all_predF_iff]
            exact ⟨hid.1, hid.2, by simp, by simp, rfl⟩
          · rintro ⟨d, (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩), hsat⟩
            · rw [satisfies_idClauseWrap_iff _ _ _ _ (by simp) (by simp)] at hsat
              exact ⟨c, hc, (IdClause.evalIds_def _ _).mpr ⟨hsat.1, hsat.2.1⟩⟩
            · rw [satisfies_idClauseWrap_iff _ _ _ _ (hcPos c hc) (hcNeg c hc),
                satisfies_idCoreToDNF_iff] at hsat
              rcases hsat.2.2.2.2 with ⟨k', hk', heq, _⟩
              exact absurd (WithBot.coe_inj.mp heq).symm hk'
        · constructor
          · rintro ⟨c, hc, hm⟩
            refine ⟨_, Or.inr ⟨c, hc, rfl⟩, ?_⟩
            rw [satisfies_idClauseWrap_iff _ _ _ _ (hcPos c hc) (hcNeg c hc),
              satisfies_idCoreToDNF_iff]
            rw [IdClause.evalMid_def, IdClause.evalIds_def] at hm
            exact ⟨hm.1.1, hm.1.2, fun m hmc ↦ congrArg WithBot.some (hm.2.2.2.1 m hmc),
              fun m hmc heq ↦ hm.2.2.2.2 m hmc (WithBot.coe_inj.mp heq),
              ⟨k, hk, rfl, hm.2.1, hm.2.2.1⟩⟩
          · rintro ⟨d, (⟨c, _, rfl⟩ | ⟨c, hc, rfl⟩), hsat⟩
            · rw [satisfies_idClauseWrap_iff _ _ _ _ (by simp) (by simp),
                modelK_satisfies_all_predF_iff] at hsat
              exact absurd (WithBot.coe_inj.mp hsat.2.2.2.2) hk
            · rw [satisfies_idClauseWrap_iff _ _ _ _ (hcPos c hc) (hcNeg c hc),
                satisfies_idCoreToDNF_iff] at hsat
              rcases hsat with ⟨h1, h2, h3, h4, ⟨k', _, heq, h5, h6⟩⟩
              rcases WithBot.coe_inj.mp heq with rfl
              exact ⟨c, hc, (IdClause.evalMid_def _ _ _).mpr
                ⟨(IdClause.evalIds_def _ _).mpr ⟨h1, h2⟩, h5, h6,
                  fun m hm ↦ WithBot.coe_inj.mp (h3 m hm),
                fun m hm heq' ↦ h4 m hm (congrArg WithBot.some heq')⟩⟩

private noncomputable def cardEquivBase {g : VarAssignment NegInt} (hg : Function.Surjective g)
    (m : ℕ) : Formula .base :=
  (Formula.predF (Classical.choose (hg (ofNatNeg m)))).and
    (.neg (.predF (Classical.choose (hg (ofNatNeg (m - 1))))))

private theorem modelK_satisfies_cardEquivBase_iff {g : VarAssignment NegInt}
    (hg : Function.Surjective g) {m : ℕ} (hm : 1 ≤ m) (w : ModelKWorld) :
    modelK.Satisfies w g (Formula.existsEqCard m 0 (.neg (.predF 0))) ↔
      modelK.Satisfies w g (cardEquivBase hg m) := by
  have hts := modelK_truthSet_existsEqCard_eq_boundary hm (g := g)
    (Classical.choose_spec (hg (ofNatNeg m))) (Classical.choose_spec (hg (ofNatNeg (m - 1))))
  rw [← OrderModel.mem_truthSet_iff, hts, OrderModel.mem_truthSet_iff]
  simp only [cardEquivBase, OrderModel.satisfies_and, OrderModel.satisfies_neg,
    modelK_satisfies_predF_iff]

private theorem exists_base_equiv_of_isModelKIdDNFDisjunct {g : VarAssignment NegInt}
    (hg : Function.Surjective g) {d : Formula .withEq} (hd : IsModelKIdDNFDisjunct d) :
    ∃ b₀ : Formula .base, ∀ w : ModelKWorld,
      modelK.Satisfies w g d ↔ modelK.Satisfies w g b₀ := by
  rw [isModelKIdDNFDisjunct_def] at hd
  rcases hd with ⟨eqs, neqs, posCards, negCards, core, hpos, hneg, _, rfl⟩
  by_cases hid : (∀ p ∈ eqs, g p.1 = g p.2) ∧ (∀ p ∈ neqs, g p.1 ≠ g p.2)
  · refine ⟨(Formula.conjList (posCards.map (cardEquivBase hg))).and
      ((Formula.conjList (negCards.map fun m ↦ .neg (cardEquivBase hg m))).and core), fun w ↦ ?_⟩
    simp only [OrderModel.satisfies_and, modelK_satisfies_conjList_iff, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OrderModel.satisfies_eqPred,
      OrderModel.satisfies_neg, OrderModel.satisfies_embedBase]
    constructor
    · rintro ⟨_, _, hp, hn, hcore⟩
      exact ⟨fun m hm ↦ (modelK_satisfies_cardEquivBase_iff hg (hpos m hm) w).mp (hp m hm),
        fun m hm ↦ by rw [← modelK_satisfies_cardEquivBase_iff hg (hneg m hm) w]; exact hn m hm,
        hcore⟩
    · rintro ⟨hp, hn, hcore⟩
      exact ⟨hid.1, hid.2,
        fun m hm ↦ (modelK_satisfies_cardEquivBase_iff hg (hpos m hm) w).mpr (hp m hm),
        fun m hm ↦ by rw [modelK_satisfies_cardEquivBase_iff hg (hneg m hm) w]; exact hn m hm,
        hcore⟩
  · refine ⟨.bot, fun w ↦ ?_⟩
    simp only [OrderModel.not_satisfies_bot, iff_false]; intro hsat
    simp only [OrderModel.satisfies_and, modelK_satisfies_conjList_iff, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OrderModel.satisfies_eqPred,
      OrderModel.satisfies_neg] at hsat
    exact hid ⟨hsat.1, hsat.2.1⟩

/-- **Claim 11** (`\label{new-boundary}`, `main.tex` lines 1374–1383): under a surjective variable
assignment `g`, every $\mathcal{L}_=$-formula $\phi$ false at $-\infty$ is $\mathcal{K}$-equivalent
under `g` to a disjunction of `IsModelKIdBoundaryDisjunct g` formulas. -/
theorem modelK_new_boundary {φ : Formula .withEq} {g : VarAssignment NegInt}
    (hg : Function.Surjective g) (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) :
    ∃ ds : List (Formula .withEq), (∀ d ∈ ds, IsModelKIdBoundaryDisjunct g d) ∧
      modelK.truthSet φ g = modelK.truthSet (Formula.disjList ds) g := by
  classical
  rcases modelK_new_into_dnf hφ with ⟨ds, hds, hts⟩
  let toBase (d : Formula .withEq) : Formula .base :=
    if hd : IsModelKIdDNFDisjunct d then
      Classical.choose (exists_base_equiv_of_isModelKIdDNFDisjunct hg hd)
    else .bot
  have htoBase : ∀ d ∈ ds, ∀ w : ModelKWorld,
      modelK.Satisfies w g d ↔ modelK.Satisfies w g (toBase d) := fun d hd w ↦ by
    have hdd := hds d hd; simp only [toBase, hdd, ↓reduceDIte]
    exact Classical.choose_spec (exists_base_equiv_of_isModelKIdDNFDisjunct hg hdd) w
  let φ₀ : Formula .base := Formula.disjList (ds.map toBase)
  have heqφ₀ : ∀ w : ModelKWorld, modelK.Satisfies w g φ ↔ modelK.Satisfies w g φ₀ := fun w ↦ by
    rw [← OrderModel.mem_truthSet_iff, hts, OrderModel.mem_truthSet_iff,
      modelK_satisfies_disjList_iff]
    simp only [φ₀, modelK_satisfies_disjList_iff, List.mem_map]
    exact ⟨fun ⟨d, hd, hsat⟩ ↦ ⟨toBase d, ⟨d, hd, rfl⟩, (htoBase d hd w).mp hsat⟩,
      fun ⟨_, ⟨d, hd, rfl⟩, hsat⟩ ↦ ⟨d, hd, (htoBase d hd w).mpr hsat⟩⟩
  have hφ₀_bot : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ₀ := fun h ↦ hφ ((heqφ₀ ⊥).mpr h)
  rcases modelK_boundary hg hφ₀_bot with ⟨bs, hbs, htsbs⟩
  refine ⟨bs.map fun b ↦ (Formula.conjList ([] : List (Formula .withEq))).and
      ((Formula.conjList ([] : List (Formula .withEq))).and b.embedBase), fun d hd ↦ ?_, ?_⟩
  · rcases List.mem_map.mp hd with ⟨b, hb, rfl⟩
    rw [isModelKIdBoundaryDisjunct_def]; exact ⟨[], [], b, hbs b hb, by simp⟩
  · ext w; rw [OrderModel.mem_truthSet_iff, OrderModel.mem_truthSet_iff, heqφ₀ w,
      ← OrderModel.mem_truthSet_iff, htsbs, OrderModel.mem_truthSet_iff,
      modelK_satisfies_disjList_iff, modelK_satisfies_disjList_iff]
    simp only [List.mem_map]
    exact ⟨fun ⟨b, hb, hs⟩ ↦ ⟨_, ⟨b, hb, rfl⟩, by simpa using hs⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hs⟩ ↦ ⟨b, hb, by simpa using hs⟩⟩

private theorem exists_validBoundaryBase_of_idBoundary {g : VarAssignment NegInt}
    {d : Formula .withEq} (hd : IsModelKIdBoundaryDisjunct g d) :
    ∃ bs : List (Formula .base), (∀ b ∈ bs, IsModelKBoundaryDisjunct g b) ∧
      ∀ w : ModelKWorld, modelK.Satisfies w g d ↔ modelK.Satisfies w g (Formula.disjList bs) := by
  classical
  rcases (isModelKIdBoundaryDisjunct_def g d).mp hd with ⟨eqs, neqs, b, hb, rfl⟩
  by_cases hid : (∀ p ∈ eqs, g p.1 = g p.2) ∧ (∀ p ∈ neqs, g p.1 ≠ g p.2)
  · refine ⟨[b], fun b' hb' ↦ (List.mem_singleton.mp hb') ▸ hb, fun w ↦ ?_⟩
    simp only [Formula.disjList_cons, Formula.disjList_nil, OrderModel.satisfies_or,
      OrderModel.not_satisfies_bot, or_false, OrderModel.satisfies_and,
      modelK_satisfies_conjList_iff, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, OrderModel.satisfies_eqPred, OrderModel.satisfies_neg,
      OrderModel.satisfies_embedBase]
    exact ⟨fun ⟨_, _, hsat⟩ ↦ hsat, fun hsat ↦ ⟨hid.1, hid.2, hsat⟩⟩
  · refine ⟨[], ⟨fun _ h ↦ (nomatch h), fun w ↦ ?_⟩⟩
    simp only [Formula.disjList_nil, OrderModel.not_satisfies_bot, iff_false]
    intro hsat
    simp only [OrderModel.satisfies_and, modelK_satisfies_conjList_iff, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OrderModel.satisfies_eqPred,
      OrderModel.satisfies_neg] at hsat
    exact hid ⟨hsat.1, hsat.2.1⟩

private theorem exists_validBoundaryBase_of_idBoundary_total (g : VarAssignment NegInt)
    (d : Formula .withEq) :
    ∃ bs : List (Formula .base), IsModelKIdBoundaryDisjunct g d →
      (∀ b ∈ bs, IsModelKBoundaryDisjunct g b) ∧
      ∀ w : ModelKWorld, modelK.Satisfies w g d ↔
        modelK.Satisfies w g (Formula.disjList bs) := by
  classical
  by_cases hd : IsModelKIdBoundaryDisjunct g d
  · rcases exists_validBoundaryBase_of_idBoundary hd with ⟨bs, hbs⟩
    exact ⟨bs, fun _ ↦ hbs⟩
  · exact ⟨[], fun h ↦ absurd h hd⟩

private noncomputable def validBoundaryBaseOf (g : VarAssignment NegInt) (d : Formula .withEq) :
    List (Formula .base) :=
  Classical.choose (exists_validBoundaryBase_of_idBoundary_total g d)

private theorem validBoundaryBaseOf_spec {g : VarAssignment NegInt} {d : Formula .withEq}
    (hd : IsModelKIdBoundaryDisjunct g d) :
    (∀ b ∈ validBoundaryBaseOf g d, IsModelKBoundaryDisjunct g b) ∧
      ∀ w : ModelKWorld, modelK.Satisfies w g d ↔
        modelK.Satisfies w g (Formula.disjList (validBoundaryBaseOf g d)) :=
  Classical.choose_spec (exists_validBoundaryBase_of_idBoundary_total g d) hd

private noncomputable def extractValidBoundaryBase (g : VarAssignment NegInt)
    (ds : List (Formula .withEq)) : List (Formula .base) :=
  ds.flatMap (validBoundaryBaseOf g)

private theorem extractValidBoundaryBase_spec {g : VarAssignment NegInt}
    {ds : List (Formula .withEq)} (hds : ∀ d ∈ ds, IsModelKIdBoundaryDisjunct g d) :
    (∀ b ∈ extractValidBoundaryBase g ds, IsModelKBoundaryDisjunct g b) ∧
      ∀ w : ModelKWorld, modelK.Satisfies w g (Formula.disjList ds) ↔
        modelK.Satisfies w g (Formula.disjList (extractValidBoundaryBase g ds)) := by
  constructor
  · intro b hb
    simp only [extractValidBoundaryBase, List.mem_flatMap] at hb
    rcases hb with ⟨d, hd, hb'⟩
    exact (validBoundaryBaseOf_spec (hds d hd)).1 b hb'
  · intro w
    simp only [modelK_satisfies_disjList_iff, extractValidBoundaryBase, List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, hsat⟩
      have hspec := (validBoundaryBaseOf_spec (hds d hd)).2 w
      rcases (modelK_satisfies_disjList_iff w g _).mp (hspec.mp hsat) with ⟨b, hb, hbsat⟩
      exact ⟨b, ⟨d, hd, hb⟩, hbsat⟩
    · rintro ⟨b, ⟨d, hd, hb'⟩, hbsat⟩
      have hspec := (validBoundaryBaseOf_spec (hds d hd)).2 w
      exact ⟨d, hd, hspec.mpr ((modelK_satisfies_disjList_iff w g _).mpr ⟨b, hb', hbsat⟩)⟩

/-- **Claim 12** (`\label{new-with-cem}`, `main.tex` line 1393): $\mathsf{CEM}$ holds throughout
$\mathcal{K}$ for all $\mathcal{L}_=$-formulas $\phi, \psi : \mathrm{Formula}\ .withEq$. -/
theorem modelK_valid_cem_withEq (φ ψ : Formula .withEq) :
    modelK.ValidInModel ((Formula.would φ ψ).or (.would φ (.neg ψ))) := by
  rw [OrderModel.validInModel_def]; intro w g; cases w using WithBot.recBotCoe with
  | coe k =>
      rw [OrderModel.satisfies_or, modelK_satisfies_would_coe, modelK_satisfies_would_coe,
        OrderModel.satisfies_neg]; tauto
  | bot =>
      rcases exists_surjective_varAssignment_agree_on (φ.freeVars ∪ ψ.freeVars) g with
        ⟨g', hg', hagree⟩
      rw [← modelK.satisfies_congr (g₁ := g') (g₂ := g) fun u hu ↦ by
        simp only [Formula.freeVars_or, Formula.freeVars_would, Formula.freeVars_neg] at hu
        exact (Finset.mem_union.mp hu).elim (hagree u) (hagree u)]
      by_cases hφ : modelK.Satisfies (⊥ : ModelKWorld) g' φ
      · rw [OrderModel.satisfies_or, modelK_satisfies_would_bot_iff, modelK_satisfies_would_bot_iff]
        by_cases hψ : modelK.Satisfies (⊥ : ModelKWorld) g' ψ
        · exact Or.inl (Or.inr ⟨⊥, hφ, fun y _ hy ↦ (le_bot_iff.mp hy) ▸ hψ⟩)
        · exact Or.inr (Or.inr ⟨⊥, hφ, fun y _ hy ↦ by
            rw [le_bot_iff.mp hy, OrderModel.satisfies_neg]; exact hψ⟩)
      · have hψ_bot : ¬ modelK.Satisfies (⊥ : ModelKWorld) g' (ψ.and (.ex 0 (.predF 0))) := by
          rw [OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff]; simp
        rcases modelK_new_boundary hg' hφ with ⟨dsφ, hdsφ, htsφ⟩
        rcases modelK_new_boundary hg' hψ_bot with ⟨dsψ, hdsψ, htsψ⟩
        rcases extractValidBoundaryBase_spec hdsφ with ⟨hbsφ, heqφ⟩
        rcases extractValidBoundaryBase_spec hdsψ with ⟨hbsψ, heqψ⟩
        refine modelK_cem_bot_of_boundary hφ ⟨_, hbsφ, fun w ↦ ?_⟩ ⟨_, hbsψ, fun w ↦ ?_⟩ <;>
          [rw [← OrderModel.mem_truthSet_iff, htsφ, OrderModel.mem_truthSet_iff, heqφ w];
           rw [← OrderModel.mem_truthSet_iff, htsψ, OrderModel.mem_truthSet_iff, heqψ w]]

/-- Soundness of the outer-modal Barcan system $\mathsf{QC2}_{=,\Box\mathrm{BF}}$ in
$\mathcal{K}$. -/
theorem modelK_valid_qc2EqModalBF {φ : Formula .withEq} (h : QC2EqModalBFProves φ) :
    modelK.ValidInModel φ := by
  induction h with
  | pl hp =>
      rw [OrderModel.validInModel_def]
      exact fun w g ↦ modelK.satisfies_of_isTautologyInstance w g hp
  | idAx α => exact modelK_valid_idAx α
  | cso α β γ => exact modelK_valid_cso α β γ
  | cen α β => exact modelK_valid_cen α β
  | cem α β => exact modelK_valid_cem_withEq α β
  | allElim x y α => exact modelK_valid_allElim x y α
  | modalBarcan x α => exact modelK_valid_modalBarcan x α
  | eqRefl x => exact modelK_valid_eqRefl x
  | eqSubst x y α => exact modelK_valid_eqSubst x y α
  | necNeq x y => exact modelK_valid_necNeq x y
  | mp _ _ ih₁ ih₂ => exact modelK_valid_mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact modelK_valid_cnec α ψs χ ih
  | allIntro hyψ hyφ _ ih => exact modelK_valid_allIntro hyψ hyφ ih

/-- **Proposition 5** (`\label{new-counter-model}`, outer-modal Barcan variant):
$\mathsf{QC2}_{=,\Box\mathrm{BF}} \nvdash \neg\mathsf{DS}$. -/
theorem not_qc2EqModalBFProves_neg_dsFormula : ¬ QC2EqModalBFProves (.neg dsFormula) := fun h ↦
  let hval := (OrderModel.validInModel_def modelK _).mp (modelK_valid_qc2EqModalBF h)
  (OrderModel.satisfies_neg _ _ _ _).mp (hval (⊥ : ModelKWorld) (fun _ ↦ negOne))
    (modelK_satisfies_dsFormula (fun _ ↦ negOne))

private theorem trivialEmptyModel_qc2_not_dsFormula : ¬ QC2Proves dsFormula := by
  let F : ConditionalLogic.SelectionFrame.{0, 0} :=
    { World := Bool
      Domain := Bool
      nonemptyWorld := ⟨false⟩
      nonemptyDomain := ⟨false⟩
      acc w v := w = v
      sel P w := {u | u ∈ P ∧ u = w}
      localDomain _ := Set.univ
      sel_subset_acc _ _ _ h := h.2.symm }
  let M : ConditionalLogic.SelectionStructure.{0, 0} := ⟨F, fun _ _ _ ↦ ∅⟩
  have hwould : ∀ {s : LangSig} (w : Bool) (g : VarAssignment Bool) (φ ψ : Formula s),
      SelectionModel.Satisfies M w g (.would φ ψ) ↔
        (SelectionModel.Satisfies M w g φ → SelectionModel.Satisfies M w g ψ) := by
    intro s w g φ ψ; rw [SelectionModel.satisfies_would]; constructor
    · intro hsub hφ
      exact (SelectionModel.mem_truthSet_iff M).mp
        (hsub ⟨(SelectionModel.mem_truthSet_iff M).mpr hφ, rfl⟩)
    · intro himp u hu
      exact hu.2.symm ▸ (SelectionModel.mem_truthSet_iff M).mpr
        (himp (hu.2 ▸ (SelectionModel.mem_truthSet_iff M).mp hu.1))
  have hval : ∀ {φ : Formula .base}, QC2Proves φ → SelectionModel.ValidInModel M φ := by
    intro φ h; induction h with
    | pl hp =>
        rw [SelectionModel.validInModel_def]
        exact fun w g ↦ SelectionModel.satisfies_of_isTautologyInstance M w g hp
    | idAx α => rw [SelectionModel.validInModel_def]; intro w g; rw [hwould]; exact id
    | cso α β γ =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_imp, SelectionModel.satisfies_and, hwould]; tauto
    | cen α β =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_imp, hwould]; exact id
    | cem α β =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_or, hwould, SelectionModel.satisfies_neg]; tauto
    | allElim x y α =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_imp, SelectionModel.satisfies_all,
          SelectionModel.satisfies_substSingle]
        exact fun h ↦ h (g y) trivial
    | @barcan x α β hx =>
        rw [SelectionModel.validInModel_def]; intro w g
        rw [SelectionModel.satisfies_imp, hwould]; intro h hα
        rw [SelectionModel.satisfies_all]; intro a ha; rw [SelectionModel.satisfies_all] at h
        have hα' : SelectionModel.Satisfies M w (Function.update g x a) α :=
          (SelectionModel.satisfies_congr M fun u hu ↦ by
            rw [Function.update_of_ne (by rintro rfl; exact hx hu)]).mp hα
        exact (hwould w (Function.update g x a) α β).mp (h a ha) hα'
    | mp _ _ ih₁ ih₂ =>
        rw [SelectionModel.validInModel_def] at ih₁ ih₂ ⊢
        exact fun w g ↦ (SelectionModel.satisfies_imp _ _ _ _ _).mp (ih₂ w g) (ih₁ w g)
    | cnec α ψs χ h' ih =>
        rw [SelectionModel.validInModel_def] at ih ⊢; intro w g
        rw [SelectionModel.satisfies_imp, hwould]; intro hws hα
        have hconj : SelectionModel.Satisfies M w g (Formula.conjList ψs) := by
          clear h' ih; induction ψs with
          | nil => simp
          | cons ξ ξs ih' =>
              rw [List.map_cons, Formula.conjList_cons, SelectionModel.satisfies_and] at hws
              rw [Formula.conjList_cons, SelectionModel.satisfies_and]
              exact ⟨(hwould w g α ξ).mp hws.1 hα, ih' hws.2⟩
        exact (SelectionModel.satisfies_imp _ _ _ _ _).mp (ih w g) hconj
    | @allIntro x y ψ α hyψ hyφ _ ih =>
        rw [Formula.freeVars_all] at hyφ; rw [SelectionModel.validInModel_def] at ih ⊢
        intro w g; rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_all]; intro hψ a _
        let g' := Function.update g y a
        have hψ' : SelectionModel.Satisfies M w g' ψ :=
          (SelectionModel.satisfies_congr M fun u hu ↦ by
            simp [g', Function.update_of_ne (show u ≠ y from fun heq ↦ hyψ (heq ▸ hu))]).mp hψ
        refine (SelectionModel.satisfies_congr M fun u hu ↦ ?_).mp
          ((SelectionModel.satisfies_substSingle _ _ _ _ _ _).mp
            ((SelectionModel.satisfies_imp _ _ _ _ _).mp (ih w g') hψ'))
        by_cases hux : u = x
        · subst hux; simp [g']
        · simp [g', Function.update_of_ne hux, Function.update_of_ne
            (show u ≠ y from fun heq ↦ hyφ (Finset.mem_erase.mpr ⟨heq ▸ hux, heq ▸ hu⟩))]
  intro h
  have hds := (SelectionModel.validInModel_def M _).mp (hval h) false (fun _ ↦ false)
  rw [dsFormula_def, SelectionModel.satisfies_and, SelectionModel.satisfies_and] at hds
  have h0 := (SelectionModel.satisfies_all _ _ _ _ _).mp hds.2.1 false trivial
  rw [Formula.pos_def, SelectionModel.satisfies_neg, hwould] at h0
  exact h0 fun hpred ↦ by
    rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred] at hpred
    exact absurd hpred (Set.notMem_empty _)

private theorem trivialEmptyModel_qc2Eq_not_dsFormula : ¬ QC2EqProves dsFormula := by
  let F : ConditionalLogic.SelectionFrame.{0, 0} :=
    { World := Bool
      Domain := Bool
      nonemptyWorld := ⟨false⟩
      nonemptyDomain := ⟨false⟩
      acc w v := w = v
      sel P w := {u | u ∈ P ∧ u = w}
      localDomain _ := Set.univ
      sel_subset_acc _ _ _ h := h.2.symm }
  let M : ConditionalLogic.SelectionStructure.{0, 0} := ⟨F, fun _ _ _ ↦ ∅⟩
  have hwould : ∀ (w : Bool) (g : VarAssignment Bool) (φ ψ : Formula .withEq),
      SelectionModel.Satisfies M w g (.would φ ψ) ↔
        (SelectionModel.Satisfies M w g φ → SelectionModel.Satisfies M w g ψ) := by
    intro w g φ ψ; rw [SelectionModel.satisfies_would]; constructor
    · intro hsub hφ
      exact (SelectionModel.mem_truthSet_iff M).mp
        (hsub ⟨(SelectionModel.mem_truthSet_iff M).mpr hφ, rfl⟩)
    · intro himp u hu
      exact hu.2.symm ▸ (SelectionModel.mem_truthSet_iff M).mpr
        (himp (hu.2 ▸ (SelectionModel.mem_truthSet_iff M).mp hu.1))
  have hval : ∀ {φ : Formula .withEq}, QC2EqProves φ → SelectionModel.ValidInModel M φ := by
    intro φ h; induction h with
    | pl hp =>
        rw [SelectionModel.validInModel_def]
        exact fun w g ↦ SelectionModel.satisfies_of_isTautologyInstance M w g hp
    | idAx α => rw [SelectionModel.validInModel_def]; intro w g; rw [hwould]; exact id
    | cso α β γ =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_imp, SelectionModel.satisfies_and, hwould]; tauto
    | cen α β =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_imp, hwould]; exact id
    | cem α β =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_or, hwould, SelectionModel.satisfies_neg]; tauto
    | allElim x y α =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_imp, SelectionModel.satisfies_all,
          SelectionModel.satisfies_substSingle]
        exact fun h ↦ h (g y) trivial
    | @barcan x α β hx =>
        rw [SelectionModel.validInModel_def]; intro w g
        rw [SelectionModel.satisfies_imp, hwould]; intro h hα
        rw [SelectionModel.satisfies_all]; intro a ha; rw [SelectionModel.satisfies_all] at h
        have hα' : SelectionModel.Satisfies M w (Function.update g x a) α :=
          (SelectionModel.satisfies_congr M fun u hu ↦ by
            rw [Function.update_of_ne (by rintro rfl; exact hx hu)]).mp hα
        exact (hwould w (Function.update g x a) α β).mp (h a ha) hα'
    | eqRefl x => rw [SelectionModel.validInModel_def]; intro w g; simp
    | eqSubst x y α =>
        rw [SelectionModel.validInModel_def]; intro w g
        rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_eqPred,
          SelectionModel.satisfies_iff, SelectionModel.satisfies_substSingle]
        intro hxy; rw [show Function.update g x (g y) = g from
          funext fun u ↦ by by_cases hux : u = x <;> simp [hux, hxy]]
    | necNeq x y =>
        rw [SelectionModel.validInModel_def]; intro w g
        simp only [SelectionModel.satisfies_imp, Formula.nec_def, hwould,
          SelectionModel.satisfies_neg, SelectionModel.satisfies_eqPred]
        exact fun hne hnne ↦ False.elim (hnne hne)
    | mp _ _ ih₁ ih₂ =>
        rw [SelectionModel.validInModel_def] at ih₁ ih₂ ⊢
        exact fun w g ↦ (SelectionModel.satisfies_imp _ _ _ _ _).mp (ih₂ w g) (ih₁ w g)
    | cnec α ψs χ h' ih =>
        rw [SelectionModel.validInModel_def] at ih ⊢; intro w g
        rw [SelectionModel.satisfies_imp, hwould]; intro hws hα
        have hconj : SelectionModel.Satisfies M w g (Formula.conjList ψs) := by
          clear h' ih; induction ψs with
          | nil => simp
          | cons ξ ξs ih' =>
              rw [List.map_cons, Formula.conjList_cons, SelectionModel.satisfies_and] at hws
              rw [Formula.conjList_cons, SelectionModel.satisfies_and]
              exact ⟨(hwould w g α ξ).mp hws.1 hα, ih' hws.2⟩
        exact (SelectionModel.satisfies_imp _ _ _ _ _).mp (ih w g) hconj
    | @allIntro x y ψ α hyψ hyφ _ ih =>
        rw [Formula.freeVars_all] at hyφ; rw [SelectionModel.validInModel_def] at ih ⊢
        intro w g; rw [SelectionModel.satisfies_imp, SelectionModel.satisfies_all]; intro hψ a _
        let g' := Function.update g y a
        have hψ' : SelectionModel.Satisfies M w g' ψ :=
          (SelectionModel.satisfies_congr M fun u hu ↦ by
            simp [g', Function.update_of_ne (show u ≠ y from fun heq ↦ hyψ (heq ▸ hu))]).mp hψ
        refine (SelectionModel.satisfies_congr M fun u hu ↦ ?_).mp
          ((SelectionModel.satisfies_substSingle _ _ _ _ _ _).mp
            ((SelectionModel.satisfies_imp _ _ _ _ _).mp (ih w g') hψ'))
        by_cases hux : u = x
        · subst hux; simp [g']
        · simp [g', Function.update_of_ne hux, Function.update_of_ne
            (show u ≠ y from fun heq ↦ hyφ (Finset.mem_erase.mpr ⟨heq ▸ hux, heq ▸ hu⟩))]
  intro h
  have hds := (SelectionModel.validInModel_def M _).mp (hval h) false (fun _ ↦ false)
  rw [dsFormula_def, SelectionModel.satisfies_and, SelectionModel.satisfies_and] at hds
  have h0 := (SelectionModel.satisfies_all _ _ _ _ _).mp hds.2.1 false trivial
  rw [Formula.pos_def, SelectionModel.satisfies_neg, hwould] at h0
  exact h0 fun hpred ↦ by
    rw [Formula.predF_def, Formula.unaryPred_def, SelectionModel.satisfies_pred] at hpred
    exact absurd hpred (Set.notMem_empty _)

/-- $\mathsf{QC2} \nvdash \mathsf{DS}$. -/
theorem not_qc2Proves_dsFormula : ¬ QC2Proves dsFormula :=
  trivialEmptyModel_qc2_not_dsFormula

/-- Literal Proposition 5 (`\label{new-counter-model}`, `main.tex` line 1311):
$\mathsf{QC2_=} \nvdash \mathsf{DS}$. -/
theorem not_qc2EqProves_dsFormula : ¬ QC2EqProves dsFormula :=
  trivialEmptyModel_qc2Eq_not_dsFormula

end Papers.arxiv_2602_04073
