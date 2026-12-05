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

public import Papers.arxiv_2602_04073.Logics
public import Mathlib.Order.WithBot
public import Mathlib.Data.Finset.Max

/-!
# Ordering Model $\mathcal{K}$ and Unprovability of $\neg\mathsf{DS}$

Formalizes Section 4 of Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`), constructing the
globally constant Lewisian ordering model $\mathcal{K}$ over $\mathbb{Z}^- \cup \{-\infty\}$,
proving Claims 1–8, and showing $\mathsf{QC2}_{\Box\mathrm{BF}} \nvdash \neg\mathsf{DS}$.

## Main declarations

* `Papers.arxiv_2602_04073.NegInt`, `ModelKWorld`, `modelKFrame`, `modelK`: ordering model
  $\mathcal{K}$ on $\mathbb{Z}^- \cup \{-\infty\}$.
* `Papers.arxiv_2602_04073.modelKFrame_isGloballyConstant`, `modelKFrame_isLewisian`,
  `not_modelKFrame_strongLimitAssumption`, `not_modelKFrame_isStalnakerian`,
  `modelKFrame_minWorlds_not_uniform`: structural properties of $\mathcal{K}$.
* `Papers.arxiv_2602_04073.modelK_satisfies_dsFormula`, `modelK_exists_wouldFree_eq_truthSet`,
  `modelK_into_dnf`, `modelK_boundary`, `modelK_valid_cem_base`, `modelK_valid_qc2ModalBF`,
  `not_qc2ModalBFProves_neg_dsFormula`: Claims 1–8 and Proposition 3.

## Source correspondence & formalization notes

* `arXiv:2602.04073v1`, `main.tex` lines 871–1259 (`\label{counter-model}`–`\label{with-cem}`).
* `ax:barcan-gc` fails at $-\infty$ in $\mathcal{K}$ (`not_modelK_validInModel_barcan`), whereas
  `QC2ModalBFProves.modalBarcan` holds (`\label{without-cem}`, `main.tex` line 1032).
* In `\label{into-dnf}` (`main.tex` lines 1117–1118), `IsModelKDNFDisjunct` enforces $n \ge 1$
  (`xs ≠ []`) on the first two disjunct schemas (strengthening literal
  `IsModelKDNFDisjunctLiteral`, which follows via empty disjunction `[]` in
  `modelK_into_dnf_literal`).
-/

public section

namespace Papers.arxiv_2602_04073

/-! ### Negative Integers and Ordering Model $\mathcal{K}$ -/

/-- Negative integers $\mathbb{Z}^- = \{z \in \mathbb{Z} \mid z < 0\}$. -/
abbrev NegInt : Type := {z : ℤ // z < 0}
/-- Greatest negative integer $-1 \in \mathbb{Z}^-$. -/
def negOne : NegInt := ⟨-1, by omega⟩
@[simp] theorem negOne_val : negOne.1 = -1 := by rfl
/-- Inhabited instance for `NegInt` via `-1`. -/
instance instInhabitedNegInt : Inhabited NegInt := ⟨negOne⟩
/-- Decrement on $\mathbb{Z}^-$: $k \mapsto k - 1$. -/
def predNeg (k : NegInt) : NegInt := ⟨k.1 - 1, by omega⟩
@[simp] theorem predNeg_val (k : NegInt) : (predNeg k).1 = k.1 - 1 := by rfl
theorem predNeg_lt (k : NegInt) : predNeg k < k := by change k.1 - 1 < k.1; omega
/-- Bijection $\mathbb{N} \to \mathbb{Z}^-$ sending $n \mapsto -(n + 1)$. -/
def ofNatNeg (n : ℕ) : NegInt := ⟨-(n : ℤ) - 1, by omega⟩
@[simp] theorem ofNatNeg_val (n : ℕ) : (ofNatNeg n).1 = -(n : ℤ) - 1 := by rfl
theorem le_negOne (k : NegInt) : k ≤ negOne := by change k.1 ≤ -1; have := k.2; omega
theorem ofNatNeg_surjective : Function.Surjective ofNatNeg := by
  rintro ⟨z, hz⟩; refine ⟨(-z - 1).toNat, ?_⟩; ext; simp only [ofNatNeg_val]; omega

/-- Worlds of $\mathcal{K}$: $W = \mathbb{Z}^- \cup \{-\infty\}$ modeled as `WithBot NegInt`. -/
abbrev ModelKWorld : Type := WithBot NegInt

/-- Predicate interpretation of $\mathcal{K}$: $I(F, k) = \{n \in \mathbb{Z}^- \mid n \leq k\}$
for $k \in \mathbb{Z}^-$, empty at $-\infty$ and for every other predicate. -/
def modelKInterp : PredicateInterp ModelKWorld NegInt := fun n i w ↦
  {args | ∃ hn : n = 1, i = 0 ∧ ∃ k : NegInt, w = (k : WithBot NegInt) ∧ args (hn ▸ 0) ≤ k}

/-- Ordering frame of $\mathcal{K}$. -/
abbrev modelKFrame : OrderFrame.{0, 0} where
  World := ModelKWorld
  Domain := NegInt
  nonempty_world := ⟨⊥⟩
  nonempty_domain := ⟨negOne⟩
  rel w x := w = ⊥ ∨ x = w
  leWorld w x y := (w = ⊥ ∧ x ≤ y) ∨ (w ≠ ⊥ ∧ x = w ∧ y = w)
  localDomain _ := Set.univ
  leWorld_sub_rel _ _ _ h := by rcases h with ⟨rfl, _⟩ | ⟨_, rfl, rfl⟩ <;> simp

/-- Ordering model $\mathcal{K} = \langle W, R, \preceq, D, I \rangle$. -/
abbrev modelK : OrderModel.{0, 0} where
  frame := modelKFrame
  interp := modelKInterp

@[simp] theorem modelKFrame_rel_iff (w x : ModelKWorld) :
    modelKFrame.rel w x ↔ w = ⊥ ∨ x = w := by rfl
@[simp] theorem modelKFrame_leWorld_iff (w x y : ModelKWorld) :
    modelKFrame.leWorld w x y ↔ (w = ⊥ ∧ x ≤ y) ∨ (w ≠ ⊥ ∧ x = w ∧ y = w) := by rfl
@[simp] theorem modelKFrame_relSet_bot : modelKFrame.relSet (⊥ : ModelKWorld) = Set.univ := by
  ext x; rw [OrderFrame.mem_relSet_iff, modelKFrame_rel_iff]; simp
@[simp] theorem modelKFrame_relSet_coe (k : NegInt) :
    modelKFrame.relSet (k : WithBot NegInt) = {(k : WithBot NegInt)} := by
  ext x; rw [OrderFrame.mem_relSet_iff, modelKFrame_rel_iff, Set.mem_singleton_iff]
  simp [WithBot.coe_ne_bot]

theorem modelK_satisfies_pred_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (n i : ℕ) (xs : Fin n → ℕ) : modelK.Satisfies w g (.pred n i xs : Formula s) ↔
      ∃ hn : n = 1, i = 0 ∧ ∃ k : NegInt, w = (k : WithBot NegInt) ∧ g (xs (hn ▸ 0)) ≤ k := by
  rw [OrderModel.satisfies_pred]; rfl

theorem modelK_not_satisfies_pred_bot {s : LangSig} (g : VarAssignment NegInt)
    (n i : ℕ) (xs : Fin n → ℕ) :
    ¬ modelK.Satisfies (⊥ : ModelKWorld) g (.pred n i xs : Formula s) := by
  rw [modelK_satisfies_pred_iff]; rintro ⟨_, _, _, h, _⟩; exact WithBot.bot_ne_coe h

theorem modelK_satisfies_predF_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (x : ℕ) : modelK.Satisfies w g (.predF x : Formula s) ↔
      ∃ k : NegInt, w = (k : WithBot NegInt) ∧ g x ≤ k := by
  rw [Formula.predF_def, Formula.unaryPred_def, modelK_satisfies_pred_iff]
  exact ⟨fun ⟨_, _, k, hw, h⟩ ↦ ⟨k, hw, h⟩, fun ⟨k, hw, h⟩ ↦ ⟨rfl, rfl, k, hw, h⟩⟩

@[simp] theorem modelK_not_satisfies_predF_bot {s : LangSig} (g : VarAssignment NegInt) (x : ℕ) :
    ¬ modelK.Satisfies (⊥ : ModelKWorld) g (.predF x : Formula s) := by
  rw [modelK_satisfies_predF_iff]; rintro ⟨_, h, _⟩; exact WithBot.bot_ne_coe h

@[simp] theorem modelK_satisfies_predF_coe {s : LangSig} (k : NegInt) (g : VarAssignment NegInt)
    (x : ℕ) : modelK.Satisfies (k : WithBot NegInt) g (.predF x : Formula s) ↔ g x ≤ k := by
  rw [modelK_satisfies_predF_iff]
  exact ⟨fun ⟨_, h, hle⟩ ↦ (WithBot.coe_inj.mp h) ▸ hle, fun hle ↦ ⟨k, rfl, hle⟩⟩

theorem modelK_satisfies_all_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (x : ℕ) (φ : Formula s) : modelK.Satisfies w g (.all x φ) ↔
      ∀ a : NegInt, modelK.Satisfies w (Function.update g x a) φ := by
  rw [OrderModel.satisfies_all]; change (∀ a ∈ Set.univ, _) ↔ _; simp

theorem modelK_satisfies_ex_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (x : ℕ) (φ : Formula s) : modelK.Satisfies w g (.ex x φ) ↔
      ∃ a : NegInt, modelK.Satisfies w (Function.update g x a) φ := by
  rw [OrderModel.satisfies_ex]; change (∃ a ∈ Set.univ, _) ↔ _; simp

theorem modelK_satisfies_would_coe {s : LangSig} (k : NegInt) (g : VarAssignment NegInt)
    (φ ψ : Formula s) : modelK.Satisfies (k : WithBot NegInt) g (.would φ ψ) ↔
      (modelK.Satisfies (k : WithBot NegInt) g φ → modelK.Satisfies (k : WithBot NegInt) g ψ) := by
  rw [OrderModel.satisfies_would, modelKFrame_relSet_coe, Set.eq_empty_iff_forall_notMem]
  refine ⟨?_, fun himp ↦ ?_⟩
  · rintro (hempty | ⟨x, ⟨hxφ, hxk⟩, hxψ⟩) hkφ
    · exact False.elim (hempty k ⟨(OrderModel.mem_truthSet_iff modelK).mpr hkφ, rfl⟩)
    · rw [Set.mem_singleton_iff] at hxk; subst hxk
      exact (OrderModel.mem_truthSet_iff modelK).mp (hxψ k
        ((OrderModel.mem_truthSet_iff modelK).mpr hkφ) (Or.inr ⟨WithBot.coe_ne_bot, rfl, rfl⟩))
  · by_cases hkφ : modelK.Satisfies (k : WithBot NegInt) g φ
    · refine Or.inr ⟨k, ⟨(OrderModel.mem_truthSet_iff modelK).mpr hkφ, rfl⟩, fun y _ hyk ↦ ?_⟩
      rcases hyk with ⟨h, _⟩ | ⟨_, rfl, _⟩
      exacts [absurd h WithBot.coe_ne_bot, (OrderModel.mem_truthSet_iff modelK).mpr (himp hkφ)]
    · exact Or.inl fun u ⟨huφ, huk⟩ ↦
        hkφ ((Set.mem_singleton_iff.mp huk) ▸ (OrderModel.mem_truthSet_iff modelK).mp huφ)

theorem modelK_satisfies_would_bot_iff {s : LangSig} (g : VarAssignment NegInt) (φ ψ : Formula s) :
    modelK.Satisfies (⊥ : ModelKWorld) g (.would φ ψ) ↔
      ((∀ x : ModelKWorld, ¬ modelK.Satisfies x g φ) ∨ ∃ x : ModelKWorld,
        modelK.Satisfies x g φ ∧ ∀ y : ModelKWorld, modelK.Satisfies y g φ → y ≤ x →
          modelK.Satisfies y g ψ) := by
  rw [OrderModel.satisfies_would, modelKFrame_relSet_bot, Set.inter_univ,
    Set.eq_empty_iff_forall_notMem]
  refine ⟨?_, ?_⟩ <;> rintro (hempty | ⟨x, hxφ, hxψ⟩)
  · exact Or.inl fun x hx ↦ hempty x ((OrderModel.mem_truthSet_iff modelK).mpr hx)
  · exact Or.inr ⟨x, (OrderModel.mem_truthSet_iff modelK).mp hxφ, fun y hyφ hyle ↦
      (OrderModel.mem_truthSet_iff modelK).mp
        (hxψ y ((OrderModel.mem_truthSet_iff modelK).mpr hyφ) (Or.inl ⟨rfl, hyle⟩))⟩
  · exact Or.inl fun x hx ↦ hempty x ((OrderModel.mem_truthSet_iff modelK).mp hx)
  · refine Or.inr ⟨x, (OrderModel.mem_truthSet_iff modelK).mpr hxφ, fun y hyφ hyle ↦ ?_⟩
    rcases hyle with ⟨_, hle⟩ | ⟨hne, _⟩
    exacts [(OrderModel.mem_truthSet_iff modelK).mpr
      (hxψ y ((OrderModel.mem_truthSet_iff modelK).mp hyφ) hle), absurd rfl hne]

theorem modelK_satisfies_ex_predF_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (x : ℕ) : modelK.Satisfies w g (.ex x (.predF x) : Formula s) ↔ w ≠ ⊥ := by
  rw [modelK_satisfies_ex_iff]; cases w using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
      simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true, iff_true]; exact ⟨k, by simp⟩

theorem modelK_truthSet_ex_predF {s : LangSig} (g : VarAssignment NegInt) (x : ℕ) :
    modelK.truthSet (.ex x (.predF x) : Formula s) g = {w : ModelKWorld | w ≠ ⊥} := by
  ext w; rw [OrderModel.mem_truthSet_iff]; exact modelK_satisfies_ex_predF_iff w g x

theorem modelK_satisfies_all_predF_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (x : ℕ) :
    modelK.Satisfies w g (.all x (.predF x) : Formula s) ↔ w = (negOne : WithBot NegInt) := by
  rw [modelK_satisfies_all_iff]; cases w using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
      simp only [Function.update_self, modelK_satisfies_predF_coe, WithBot.coe_inj]
      exact ⟨fun h ↦ le_antisymm (le_negOne k) (h negOne), fun h a ↦ h ▸ le_negOne a⟩

theorem modelK_satisfies_all_neg_predF_iff {s : LangSig} (w : ModelKWorld)
    (g : VarAssignment NegInt) (x : ℕ) :
    modelK.Satisfies w g (.all x (.neg (.predF x)) : Formula s) ↔ w = ⊥ := by
  rw [modelK_satisfies_all_iff]; cases w using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
      simp only [OrderModel.satisfies_neg, Function.update_self, modelK_satisfies_predF_coe,
        WithBot.coe_ne_bot, iff_false, not_forall, Decidable.not_not]; exact ⟨k, le_rfl⟩

theorem modelK_satisfies_ex_neg_predF_iff {s : LangSig} (w : ModelKWorld)
    (g : VarAssignment NegInt) (x : ℕ) :
    modelK.Satisfies w g (.ex x (.neg (.predF x)) : Formula s) ↔ w ≠ (negOne : WithBot NegInt) := by
  rw [modelK_satisfies_ex_iff]; cases w using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
      simp only [OrderModel.satisfies_neg, Function.update_self, modelK_satisfies_predF_coe,
        ne_eq, WithBot.coe_inj]
      exact ⟨fun ⟨a, ha⟩ h ↦ ha (h ▸ le_negOne a),
        fun hk ↦ ⟨negOne, fun h ↦ hk (le_antisymm (le_negOne k) h)⟩⟩

/-! ### Structural Properties of $\mathcal{K}$ and Claims 1–4 -/

/-- `modelKFrame` has globally constant local domains. -/
theorem modelKFrame_isGloballyConstant : modelKFrame.IsGloballyConstant := by
  rw [OrderFrame.isGloballyConstant_def]; exact fun _ ↦ rfl

/-- `modelKFrame` is a Lewisian ordering frame. -/
theorem modelKFrame_isLewisian : modelKFrame.IsLewisian where
  refl _ := Or.inr rfl
  trans _ _ _ hxy hyz := by
    rcases hxy with ⟨rfl, hxy⟩ | ⟨hw, rfl, rfl⟩ <;> rcases hyz with ⟨h, hyz⟩ | ⟨hw', _, rfl⟩
    exacts [Or.inl ⟨rfl, le_trans hxy hyz⟩, absurd rfl hw', absurd h hw, Or.inr ⟨hw, rfl, rfl⟩]
  stronglyConnected {w _ _} hx hy := by
    cases w using WithBot.recBotCoe with
    | bot => exact (le_total _ _).imp (fun h ↦ Or.inl ⟨rfl, h⟩) (fun h ↦ Or.inl ⟨rfl, h⟩)
    | coe _ =>
        rcases hx with h | rfl; · exact absurd h WithBot.coe_ne_bot
        rcases hy with h | rfl; · exact absurd h WithBot.coe_ne_bot
        exact Or.inl (Or.inr ⟨WithBot.coe_ne_bot, rfl, rfl⟩)
  weakCentering {w _} hx := by
    cases w using WithBot.recBotCoe with
    | bot => exact Or.inl ⟨rfl, bot_le⟩
    | coe _ =>
        rcases hx with h | rfl
        exacts [absurd h WithBot.coe_ne_bot, Or.inr ⟨WithBot.coe_ne_bot, rfl, rfl⟩]
  strongCentering hxw := by rcases hxw with ⟨rfl, h2⟩ | h; exacts [le_bot_iff.mp h2, h.2.1]

/-- `modelKFrame` fails the Strong Limit Assumption. -/
theorem not_modelKFrame_strongLimitAssumption : ¬ modelKFrame.StrongLimitAssumption := by
  rw [OrderFrame.strongLimitAssumption_def]; intro hsla
  rcases hsla {w : ModelKWorld | w ≠ ⊥} (⊥ : ModelKWorld) with hempty | ⟨x, ⟨hx, _⟩, hxmin⟩
  · have hmem : (negOne : WithBot NegInt) ∈
        {w : ModelKWorld | w ≠ ⊥} ∩ modelKFrame.relSet (⊥ : ModelKWorld) :=
      ⟨WithBot.coe_ne_bot, (OrderFrame.mem_relSet_iff modelKFrame).mpr (Or.inl rfl)⟩
    rw [hempty] at hmem; exact hmem
  · cases x using WithBot.recBotCoe with
    | bot => exact hx rfl
    | coe k =>
        exact (ne_of_lt (predNeg_lt k)) (WithBot.coe_inj.mp (hxmin (predNeg k)
          WithBot.coe_ne_bot (Or.inl ⟨rfl, WithBot.coe_le_coe.mpr (predNeg_lt k).le⟩))).symm

/-- `modelKFrame` is not Stalnakerian. -/
theorem not_modelKFrame_isStalnakerian : ¬ modelKFrame.IsStalnakerian := by
  rw [OrderFrame.isStalnakerian_def]; exact fun h ↦ not_modelKFrame_strongLimitAssumption h.2

/-- Defining $f(P, w) = \min_{\preceq_w}(P)$ on `modelKFrame` violates Uniformity at $-\infty$. -/
theorem modelKFrame_minWorlds_not_uniform :
    modelKFrame.minWorlds (⊥ : ModelKWorld) {w : ModelKWorld | w ≠ ⊥} = ∅ ∧
      modelKFrame.minWorlds (⊥ : ModelKWorld) {(negOne : WithBot NegInt)} =
        {(negOne : WithBot NegInt)} := by
  refine ⟨?_, ?_⟩
  · ext w; rw [OrderFrame.mem_minWorlds_iff]; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw, _, hmin⟩; cases w using WithBot.recBotCoe with
    | bot => exact hw rfl
    | coe k =>
        rcases hmin (predNeg k) WithBot.coe_ne_bot (Or.inl trivial) with ⟨_, h⟩ | ⟨hne, _⟩
        exacts [not_lt_of_ge (WithBot.coe_le_coe.mp h) (predNeg_lt k), hne rfl]
  · ext w; rw [OrderFrame.mem_minWorlds_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl rfl, fun y hy _ ↦ Or.inl ⟨rfl, by rw [h, hy]⟩⟩⟩

/-- **Claim 1**: $\mathcal{K}, -\infty \Vdash \mathsf{DS}$. -/
theorem modelK_satisfies_dsFormula {s : LangSig} (g : VarAssignment NegInt) :
    modelK.Satisfies (⊥ : ModelKWorld) g (dsFormula : Formula s) := by
  rw [dsFormula_def, OrderModel.satisfies_and, OrderModel.satisfies_and]
  refine ⟨(modelK_satisfies_ex_iff _ _ _ _).mpr ⟨negOne, OrderModel.satisfies_top _ _ _⟩, ?_, ?_⟩
  · rw [modelK_satisfies_all_iff]; intro k
    rw [Formula.pos_def, OrderModel.satisfies_neg, modelK_satisfies_would_bot_iff]; push Not
    exact ⟨⟨(k : WithBot NegInt), by simp⟩, fun x hx ↦ ⟨x, hx, le_rfl, by simp⟩⟩
  · rw [modelK_satisfies_all_iff]; intro k; rw [modelK_satisfies_ex_iff]
    refine ⟨predNeg k, (modelK_satisfies_would_bot_iff _ _ _).mpr
      (Or.inr ⟨(predNeg k : WithBot NegInt), by simp, fun y hy hyle ↦ ?_⟩)⟩
    cases y using WithBot.recBotCoe with
    | bot => simp at hy
    | coe j =>
        rw [WithBot.coe_le_coe] at hyle; simp [not_le.mpr (lt_of_le_of_lt hyle (predNeg_lt k))]

/-- **Claim 2**: $\mathcal{K}, k, g \Vdash \phi \iff
\mathcal{K}, k, g \Vdash \phi^-$ for all $k \in \mathbb{Z}^-$. -/
theorem modelK_satisfies_coe_replaceWouldWithImp {s : LangSig} (φ : Formula s)
    (g : VarAssignment NegInt) (k : NegInt) :
    modelK.Satisfies (k : WithBot NegInt) g φ ↔
      modelK.Satisfies (k : WithBot NegInt) g φ.replaceWouldWithImp := by
  induction φ generalizing g with
  | pred _ _ _ | extra _ => simp
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | would _ _ ih₁ ih₂ =>
      rw [modelK_satisfies_would_coe, Formula.replaceWouldWithImp_would, OrderModel.satisfies_imp,
        ih₁, ih₂]
  | all x _ ih =>
      simp only [Formula.replaceWouldWithImp_all, modelK_satisfies_all_iff]
      exact forall_congr' fun a ↦ ih (Function.update g x a)

/-- **Claim 2** (set form): $[\phi]^g \cap \mathbb{Z}^- = [\phi^-]^g \cap \mathbb{Z}^-$. -/
theorem modelK_truthSet_inter_coe_replaceWouldWithImp {s : LangSig} (φ : Formula s)
    (g : VarAssignment NegInt) :
    {w ∈ modelK.truthSet φ g | w ≠ (⊥ : ModelKWorld)} =
      {w ∈ modelK.truthSet φ.replaceWouldWithImp g | w ≠ (⊥ : ModelKWorld)} := by
  ext w; change (_ ∧ w ≠ (⊥ : ModelKWorld)) ↔ (_ ∧ w ≠ (⊥ : ModelKWorld))
  rw [OrderModel.mem_truthSet_iff, OrderModel.mem_truthSet_iff]
  cases w using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
      simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true, and_true]
      exact modelK_satisfies_coe_replaceWouldWithImp φ g k

/-- Validity of `idAx` ($\phi > \phi$) in $\mathcal{K}$. -/
theorem modelK_valid_idAx {s : LangSig} (φ : Formula s) :
    modelK.ValidInModel (.would φ φ) := by
  rw [OrderModel.validInModel_def]; intro w g; cases w using WithBot.recBotCoe with
  | coe k => rw [modelK_satisfies_would_coe]; exact id
  | bot =>
      rw [modelK_satisfies_would_bot_iff]; by_cases h : ∃ x : ModelKWorld, modelK.Satisfies x g φ
      · rcases h with ⟨x, hx⟩; exact Or.inr ⟨x, hx, fun _ hy _ ↦ hy⟩
      · push Not at h; exact Or.inl h

/-- Validity of `cso` in $\mathcal{K}$. -/
theorem modelK_valid_cso {s : LangSig} (φ ψ χ : Formula s) :
    modelK.ValidInModel
      (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ))) (.would ψ χ)) := by
  rw [OrderModel.validInModel_def]; intro w g; cases w using WithBot.recBotCoe with
  | coe k =>
      simp only [OrderModel.satisfies_imp, OrderModel.satisfies_and, modelK_satisfies_would_coe]
      tauto
  | bot =>
      rw [OrderModel.satisfies_imp, OrderModel.satisfies_and, OrderModel.satisfies_and]
      rintro ⟨hφψ, hψφ, hφχ⟩; rw [modelK_satisfies_would_bot_iff] at hφψ hψφ hφχ ⊢
      by_cases hψ : ∃ u : ModelKWorld, modelK.Satisfies u g ψ
      · rcases hψ with ⟨u₀, hu₀⟩
        rcases hψφ with h | ⟨xψ, hxψ, h_le_ψ⟩; · exact absurd hu₀ (h u₀)
        have hxψ_φ := h_le_ψ xψ hxψ le_rfl
        rcases hφψ with h | ⟨xφ, hxφ, h_le_φ⟩; · exact absurd hxψ_φ (h xψ)
        rcases hφχ with h | ⟨xχ, hxχ, h_le_χ⟩; · exact absurd hxψ_φ (h xψ)
        refine Or.inr ⟨min xψ (min xφ xχ), ?_, fun y hyψ hym ↦
          h_le_χ y (h_le_ψ y hyψ (le_trans hym (min_le_left _ _)))
            (le_trans hym (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
        rcases min_choice xψ (min xφ xχ) with h1 | h1; · rwa [h1]
        rcases min_choice xφ xχ with h2 | h2; · rw [h1, h2]; exact h_le_φ xφ hxφ le_rfl
        rw [h1, h2]; exact h_le_φ xχ hxχ (h2 ▸ min_le_left xφ xχ)
      · push Not at hψ; exact Or.inl hψ

/-- Validity of `cen` ($(\phi > \psi) \supset (\phi \supset \psi)$) in $\mathcal{K}$. -/
theorem modelK_valid_cen {s : LangSig} (φ ψ : Formula s) :
    modelK.ValidInModel (.imp (.would φ ψ) (.imp φ ψ)) := by
  rw [OrderModel.validInModel_def]; intro w g; cases w using WithBot.recBotCoe with
  | coe k => simp only [OrderModel.satisfies_imp, modelK_satisfies_would_coe]; exact id
  | bot =>
      rw [OrderModel.satisfies_imp, OrderModel.satisfies_imp, modelK_satisfies_would_bot_iff]
      rintro (hempty | ⟨_, _, hx⟩) hbot; exacts [absurd hbot (hempty ⊥), hx ⊥ hbot bot_le]

/-- Validity of `allElim` ($\forall x\,\phi \supset \phi[y/x]$) in $\mathcal{K}$. -/
theorem modelK_valid_allElim {s : LangSig} (x y : ℕ) (φ : Formula s) :
    modelK.ValidInModel (.imp (.all x φ) (φ.substSingle x y)) := by
  rw [OrderModel.validInModel_def]; intro w g
  rw [OrderModel.satisfies_imp, modelK_satisfies_all_iff, OrderModel.satisfies_substSingle]
  exact fun h ↦ h (g y)

/-- Truth condition for $\Box\phi$ in $\mathcal{K}$. -/
theorem modelK_satisfies_nec_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (φ : Formula s) : modelK.Satisfies w g φ.nec ↔
      ∀ u : ModelKWorld, modelKFrame.rel w u → modelK.Satisfies u g φ := by
  rw [Formula.nec_def]; cases w using WithBot.recBotCoe with
  | coe k => rw [modelK_satisfies_would_coe]; simp
  | bot =>
      rw [modelK_satisfies_would_bot_iff]
      refine ⟨fun h u _ ↦ ?_, fun hall ↦
        Or.inl fun u hu ↦ (OrderModel.satisfies_neg _ _ _ _).mp hu (hall u (Or.inl rfl))⟩
      rcases h with hall | ⟨x, hx, hle⟩
      · by_contra hu; exact hall u (by simpa using hu)
      · exact False.elim (OrderModel.not_satisfies_bot _ _ _ (hle x hx le_rfl))

/-- Validity of $\forall x\,\Box\phi \supset \Box\forall x\,\phi$ in $\mathcal{K}$. -/
theorem modelK_valid_modalBarcan {s : LangSig} (x : ℕ) (φ : Formula s) :
    modelK.ValidInModel (.imp (.all x (.nec φ)) (.nec (.all x φ))) := by
  rw [OrderModel.validInModel_def]; intro w g
  rw [OrderModel.satisfies_imp, modelK_satisfies_all_iff, modelK_satisfies_nec_iff]
  intro h u hrel; rw [modelK_satisfies_all_iff]
  exact fun a ↦ (modelK_satisfies_nec_iff w (Function.update g x a) φ).mp (h a) u hrel

/-- Validity of `eqRefl` ($x = x$) in $\mathcal{K}$. -/
theorem modelK_valid_eqRefl (x : ℕ) : modelK.ValidInModel (.eqPred x x) := by
  rw [OrderModel.validInModel_def]; intro w g; simp

/-- Validity of `eqSubst` in $\mathcal{K}$. -/
theorem modelK_valid_eqSubst (x y : ℕ) (φ : Formula .withEq) :
    modelK.ValidInModel (.imp (.eqPred x y) (φ.iff (φ.substSingle x y))) := by
  rw [OrderModel.validInModel_def]; intro w g
  rw [OrderModel.satisfies_imp, OrderModel.satisfies_eqPred, OrderModel.satisfies_iff,
    OrderModel.satisfies_substSingle]
  intro hxy; rw [show Function.update g x (g y) = g from
    funext fun u ↦ by by_cases hux : u = x <;> simp [hux, hxy]]

/-- Validity of `necNeq` ($x \neq y \supset \Box(x \neq y)$) in $\mathcal{K}$. -/
theorem modelK_valid_necNeq (x y : ℕ) :
    modelK.ValidInModel (.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y)))) := by
  rw [OrderModel.validInModel_def]; intro w g
  rw [OrderModel.satisfies_imp, modelK_satisfies_nec_iff]; intro hne u _; simpa using hne

theorem modelK_satisfies_conjList_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (ψs : List (Formula s)) :
    modelK.Satisfies w g (Formula.conjList ψs) ↔ ∀ ψ ∈ ψs, modelK.Satisfies w g ψ := by
  induction ψs with | nil => simp | cons _ _ ih => simp [ih]

theorem modelK_satisfies_disjList_iff {s : LangSig} (w : ModelKWorld) (g : VarAssignment NegInt)
    (ψs : List (Formula s)) :
    modelK.Satisfies w g (Formula.disjList ψs) ↔ ∃ ψ ∈ ψs, modelK.Satisfies w g ψ := by
  induction ψs with | nil => simp | cons _ _ ih => simp [ih]

/-- Preservation of `modelK.ValidInModel` under `mp`. -/
theorem modelK_valid_mp {s : LangSig} {φ ψ : Formula s}
    (hφ : modelK.ValidInModel φ) (himp : modelK.ValidInModel (.imp φ ψ)) :
    modelK.ValidInModel ψ := by
  rw [OrderModel.validInModel_def] at hφ himp ⊢
  exact fun w g ↦ (OrderModel.satisfies_imp _ _ _ _ _).mp (himp w g) (hφ w g)

/-- Preservation of `modelK.ValidInModel` under `cnec` (`main.tex` lines 1045–1050). -/
theorem modelK_valid_cnec {s : LangSig} (φ : Formula s) (ψs : List (Formula s)) (χ : Formula s)
    (h : modelK.ValidInModel (.imp (Formula.conjList ψs) χ)) :
    modelK.ValidInModel (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ)) := by
  rw [OrderModel.validInModel_def] at h ⊢; intro w g
  rw [OrderModel.satisfies_imp, modelK_satisfies_conjList_iff]; intro hws
  cases w using WithBot.recBotCoe with
  | coe k =>
      rw [modelK_satisfies_would_coe]; intro hkφ
      exact (OrderModel.satisfies_imp _ _ _ _ _).mp (h k g)
        ((modelK_satisfies_conjList_iff k g ψs).mpr fun ψ hψ ↦
          (modelK_satisfies_would_coe k g φ ψ).mp
            (hws (.would φ ψ) (List.mem_map_of_mem hψ)) hkφ)
  | bot =>
      rw [modelK_satisfies_would_bot_iff]
      by_cases hφ : ∃ u : ModelKWorld, modelK.Satisfies u g φ
      · rcases hφ with ⟨u₀, hu₀⟩
        have hex : ∀ ls : List (Formula s), (∀ ξ ∈ ls, modelK.Satisfies ⊥ g (.would φ ξ)) →
            ∃ x : ModelKWorld, modelK.Satisfies x g φ ∧ ∀ y : ModelKWorld,
              modelK.Satisfies y g φ → y ≤ x → ∀ ξ ∈ ls, modelK.Satisfies y g ξ := by
          intro ls hls; induction ls with
          | nil => exact ⟨u₀, hu₀, fun _ _ _ _ hmem ↦ nomatch hmem⟩
          | cons ψ ls ih =>
              rcases ih (fun ξ hξ ↦ hls ξ (List.mem_cons_of_mem _ hξ)) with ⟨x₂, hx₂φ, hx₂⟩
              rcases (modelK_satisfies_would_bot_iff g φ ψ).mp (hls ψ (by simp)) with
                h_abs | ⟨x₁, hx₁φ, hx₁⟩
              · exact absurd hu₀ (h_abs u₀)
              · refine ⟨min x₁ x₂, by rcases min_choice x₁ x₂ with hm | hm <;> rwa [hm],
                  fun y hyφ hyle ξ hξ ↦ (List.mem_cons.mp hξ).elim
                    (fun he ↦ he ▸ hx₁ y hyφ (le_trans hyle (min_le_left _ _)))
                    (hx₂ y hyφ (le_trans hyle (min_le_right _ _)) ξ)⟩
        rcases hex ψs (fun ξ hξ ↦ hws (.would φ ξ) (List.mem_map_of_mem hξ)) with ⟨x, hxφ, hxall⟩
        exact Or.inr ⟨x, hxφ, fun y hyφ hyle ↦ (OrderModel.satisfies_imp _ _ _ _ _).mp (h y g)
          ((modelK_satisfies_conjList_iff y g ψs).mpr (hxall y hyφ hyle))⟩
      · push Not at hφ; exact Or.inl hφ

/-- Preservation of `modelK.ValidInModel` under `allIntro` (`rule:uintro-c`). -/
theorem modelK_valid_allIntro {s : LangSig} {x y : ℕ} {ψ φ : Formula s}
    (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars)
    (h : modelK.ValidInModel (.imp ψ (φ.substSingle x y))) :
    modelK.ValidInModel (.imp ψ (.all x φ)) := by
  rw [Formula.freeVars_all] at hyφ; rw [OrderModel.validInModel_def] at h ⊢; intro w g
  rw [OrderModel.satisfies_imp, modelK_satisfies_all_iff]; intro hψ a
  let g' := Function.update g y a
  have hψ' : modelK.Satisfies w g' ψ := (modelK.satisfies_congr fun u hu ↦ by
    simp [g', Function.update_of_ne (show u ≠ y from fun heq ↦ hyψ (heq ▸ hu))]).mp hψ
  refine (modelK.satisfies_congr fun u hu ↦ ?_).mp
    ((OrderModel.satisfies_substSingle _ _ _ _ _ _).mp
      ((OrderModel.satisfies_imp _ _ _ _ _).mp (h w g') hψ'))
  by_cases hux : u = x
  · subst hux; simp [g']
  · simp [g', Function.update_of_ne hux, Function.update_of_ne
      (show u ≠ y from fun heq ↦ hyφ (Finset.mem_erase.mpr ⟨heq ▸ hux, heq ▸ hu⟩))]

/-- Failure of `ax:barcan-gc` at $-\infty$ in $\mathcal{K}$. -/
theorem not_modelK_validInModel_barcan :
    ¬ modelK.ValidInModel
      (.imp (.all 0 (.would (.ex 1 (.predF 1)) (.neg (.predF 0))))
        (.would (.ex 1 (.predF 1)) (.all 0 (.neg (.predF 0)))) : Formula .base) := by
  rw [OrderModel.validInModel_def]; intro hval; let g : VarAssignment NegInt := fun _ ↦ negOne
  have hall : modelK.Satisfies ⊥ g
      (.all 0 (.would (.ex 1 (.predF 1)) (.neg (.predF 0))) : Formula .base) := by
    rw [modelK_satisfies_all_iff]; intro a; rw [modelK_satisfies_would_bot_iff]
    refine Or.inr ⟨(predNeg a : WithBot NegInt),
      (modelK_satisfies_ex_predF_iff _ _ _).mpr WithBot.coe_ne_bot, fun y hy hyle ↦ ?_⟩
    cases y using WithBot.recBotCoe with
    | bot => exact absurd rfl ((modelK_satisfies_ex_predF_iff _ _ _).mp hy)
    | coe j =>
        rw [WithBot.coe_le_coe] at hyle; simp [not_le.mpr (lt_of_le_of_lt hyle (predNeg_lt a))]
  rcases (modelK_satisfies_would_bot_iff g _ _).mp
      ((OrderModel.satisfies_imp _ _ _ _ _).mp (hval ⊥ g) hall) with hempty | ⟨x, hx, hle⟩
  · exact hempty (negOne : WithBot NegInt)
      ((modelK_satisfies_ex_predF_iff _ _ _).mpr WithBot.coe_ne_bot)
  · exact ((modelK_satisfies_ex_predF_iff x g 1).mp hx)
      ((modelK_satisfies_all_neg_predF_iff x g 0).mp (hle x hx le_rfl))

/-- **Remark**: every assignment `g` agrees on any finite set `S` with a
surjective assignment `g'`. -/
theorem exists_surjective_varAssignment_agree_on (S : Finset ℕ) (g : VarAssignment NegInt) :
    ∃ g' : VarAssignment NegInt, Function.Surjective g' ∧ ∀ x ∈ S, g' x = g x := by
  let B : ℕ := if hS : S.Nonempty then S.max' hS + 1 else 0
  refine ⟨fun n ↦ if n < B then g n else ofNatNeg (n - B), fun k ↦ ?_, fun x hx ↦ ?_⟩
  · rcases ofNatNeg_surjective k with ⟨m, rfl⟩
    exact ⟨B + m, by simp [show ¬ B + m < B by omega]⟩
  · have hxlt : x < B := by
      dsimp [B]; split_ifs with hS
      exacts [Nat.lt_succ_of_le (Finset.le_max' S x hx), absurd ⟨x, hx⟩ hS]
    simp [hxlt]

/-- **Claim 4** (`\label{would-free}`, explicit witness): if $\mathcal{K}, -\infty, g \nVdash \phi$,
then $[\phi]^g = [\phi^- \wedge \exists x_0\,F(x_0)]^g$. -/
theorem modelK_truthSet_eq_replaceWouldWithImp_and_ex_predF {s : LangSig} {φ : Formula s}
    {g : VarAssignment NegInt} (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) :
    modelK.truthSet φ g = modelK.truthSet (φ.replaceWouldWithImp.and (.ex 0 (.predF 0))) g := by
  ext w; rw [OrderModel.mem_truthSet_iff, OrderModel.mem_truthSet_iff,
    OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff]
  cases w using WithBot.recBotCoe with
  | bot => simp [hφ]
  | coe k =>
      simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true, and_true]
      exact modelK_satisfies_coe_replaceWouldWithImp φ g k

/-- **Claim 4**: if $\mathcal{K}, -\infty, g \nVdash \phi$, there exists a
`>`-free formula $\phi^\star$ with $[\phi]^g = [\phi^\star]^g$. -/
theorem modelK_exists_wouldFree_eq_truthSet {s : LangSig} {φ : Formula s}
    {g : VarAssignment NegInt} (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) :
    ∃ φStar : Formula s, φStar.IsWouldFree ∧ modelK.truthSet φ g = modelK.truthSet φStar g :=
  ⟨φ.replaceWouldWithImp.and (.ex 0 (.predF 0)),
    by simp [Formula.isWouldFree_replaceWouldWithImp, Formula.predF_def, Formula.unaryPred_def],
    modelK_truthSet_eq_replaceWouldWithImp_and_ex_predF hφ⟩

/-! ### Claims 5–8: Monadic QE, DNF, Boundary Disjuncts, and $\mathsf{CEM}$ -/

/-- Permitted disjunct shapes for Claim 5 (`\label{into-dnf}`, `main.tex` lines 1117–1121). -/
def IsModelKDNFDisjunct (d : Formula .base) : Prop :=
  (∃ xs ys : List ℕ, xs ≠ [] ∧
    d = (Formula.conjList (xs.map Formula.predF)).and
      (Formula.conjList (ys.map fun y ↦ .neg (.predF y)))) ∨
  (∃ xs : List ℕ, xs ≠ [] ∧
    d = (Formula.conjList (xs.map Formula.predF)).and (.ex 0 (.neg (.predF 0)))) ∨
  (∃ xs : List ℕ,
    d = (Formula.conjList (xs.map fun x ↦ .neg (.predF x))).and (.ex 0 (.predF 0))) ∨
  d = (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0))) ∨
  d = Formula.all 0 (.predF 0)

theorem isModelKDNFDisjunct_def (d : Formula .base) :
    IsModelKDNFDisjunct d =
      ((∃ xs ys : List ℕ, xs ≠ [] ∧
          d = (Formula.conjList (xs.map Formula.predF)).and
            (Formula.conjList (ys.map fun y ↦ .neg (.predF y)))) ∨
        (∃ xs : List ℕ, xs ≠ [] ∧
          d = (Formula.conjList (xs.map Formula.predF)).and (.ex 0 (.neg (.predF 0)))) ∨
        (∃ xs : List ℕ,
          d = (Formula.conjList (xs.map fun x ↦ .neg (.predF x))).and (.ex 0 (.predF 0))) ∨
        d = (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0))) ∨
        d = Formula.all 0 (.predF 0)) := by rfl

private structure BaseClause where
  pos : List ℕ
  neg : List ℕ

private structure BaseNF where
  bBot : Bool
  bTop : Bool
  cs : List BaseClause

private def BaseClause.eval (c : BaseClause) (k : NegInt) (g : VarAssignment NegInt) : Prop :=
  (∀ x ∈ c.pos, g x ≤ k) ∧ (∀ y ∈ c.neg, ¬ g y ≤ k)

private def BaseNF.eval (nf : BaseNF) (w : ModelKWorld) (g : VarAssignment NegInt) : Prop :=
  WithBot.recBotCoe (nf.bBot = true)
    (fun k ↦ if k = negOne then nf.bTop = true else ∃ c ∈ nf.cs, c.eval k g) w

private def andBaseClauses (cs₁ cs₂ : List BaseClause) : List BaseClause :=
  cs₁.flatMap fun c₁ ↦ cs₂.map fun c₂ ↦ ⟨c₁.pos ++ c₂.pos, c₁.neg ++ c₂.neg⟩

private theorem eval_andBaseClauses {cs₁ cs₂ : List BaseClause} {k : NegInt}
    {g : VarAssignment NegInt} : (∃ c ∈ andBaseClauses cs₁ cs₂, c.eval k g) ↔
      (∃ c ∈ cs₁, c.eval k g) ∧ (∃ c ∈ cs₂, c.eval k g) := by
  simp only [andBaseClauses, List.mem_flatMap, List.mem_map]; constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hp, hn⟩
    simp only [List.mem_append, or_imp, forall_and] at hp hn
    exact ⟨⟨c₁, hc₁, hp.1, hn.1⟩, ⟨c₂, hc₂, hp.2, hn.2⟩⟩
  · rintro ⟨⟨c₁, hc₁, hp₁, hn₁⟩, ⟨c₂, hc₂, hp₂, hn₂⟩⟩
    refine ⟨⟨c₁.pos ++ c₂.pos, c₁.neg ++ c₂.neg⟩, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_⟩
    simp only [BaseClause.eval, List.mem_append, or_imp, forall_and]
    exact ⟨⟨hp₁, hp₂⟩, hn₁, hn₂⟩

private def negBaseClause (c : BaseClause) : List BaseClause :=
  (c.pos.map fun x ↦ ⟨[], [x]⟩) ++ (c.neg.map fun y ↦ ⟨[y], []⟩)

private theorem eval_negBaseClause {c : BaseClause} {k : NegInt} {g : VarAssignment NegInt} :
    (∃ d ∈ negBaseClause c, d.eval k g) ↔ ¬ c.eval k g := by
  simp only [negBaseClause, List.mem_append, List.mem_map, BaseClause.eval]; constructor
  · rintro ⟨_, (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩), hp, hn⟩ ⟨hc₁, hc₂⟩
    exacts [hn x List.mem_cons_self (hc₁ x hx), hc₂ y hy (hp y List.mem_cons_self)]
  · intro h; rcases not_and_or.mp h with h₁ | h₂
    · push Not at h₁; rcases h₁ with ⟨x, hx, hkx⟩
      exact ⟨⟨[], [x]⟩, Or.inl ⟨x, hx, rfl⟩, by simp,
        fun y hy ↦ (List.mem_singleton.mp hy) ▸ not_le.mpr hkx⟩
    · push Not at h₂; rcases h₂ with ⟨y, hy, hky⟩
      exact ⟨⟨[y], []⟩, Or.inr ⟨y, hy, rfl⟩, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hky, by simp⟩

private def BaseNF.neg (nf : BaseNF) : BaseNF :=
  ⟨!nf.bBot, !nf.bTop, nf.cs.foldr (fun c acc ↦ andBaseClauses (negBaseClause c) acc) [⟨[], []⟩]⟩

private theorem BaseNF.eval_neg (nf : BaseNF) (w : ModelKWorld) (g : VarAssignment NegInt) :
    nf.neg.eval w g ↔ ¬ nf.eval w g := by
  cases w using WithBot.recBotCoe with
  | bot => simp [BaseNF.eval, BaseNF.neg]
  | coe k =>
      dsimp [BaseNF.eval, BaseNF.neg]; split_ifs; · simp
      induction nf.cs with
      | nil => simp [BaseClause.eval]
      | cons c cs ih =>
          simp only [List.foldr_cons, eval_andBaseClauses, eval_negBaseClause, ih, List.mem_cons,
            exists_eq_or_imp, not_or]

private def BaseNF.or (nf₁ nf₂ : BaseNF) : BaseNF :=
  ⟨nf₁.bBot || nf₂.bBot, nf₁.bTop || nf₂.bTop, nf₁.cs ++ nf₂.cs⟩

private theorem BaseNF.eval_or (nf₁ nf₂ : BaseNF) (w : ModelKWorld) (g : VarAssignment NegInt) :
    (nf₁.or nf₂).eval w g ↔ nf₁.eval w g ∨ nf₂.eval w g := by
  cases w using WithBot.recBotCoe with
  | bot => simp [BaseNF.eval, BaseNF.or]
  | coe k =>
      dsimp [BaseNF.eval, BaseNF.or]; split_ifs
      · simp
      · simp only [List.mem_append, or_and_right, exists_or]

private def BaseNF.exVar (x : ℕ) (nf : BaseNF) : BaseNF :=
  ⟨nf.bBot, nf.bTop, (nf.cs.filter fun c ↦ !(decide (x ∈ c.pos) && decide (x ∈ c.neg))).map
    fun c ↦ ⟨c.pos.filter (· != x), c.neg.filter (· != x)⟩⟩

private theorem BaseNF.eval_exVar (x : ℕ) (nf : BaseNF) (w : ModelKWorld)
    (g : VarAssignment NegInt) :
    (nf.exVar x).eval w g ↔ ∃ a : NegInt, nf.eval w (Function.update g x a) := by
  cases w using WithBot.recBotCoe with
  | bot => simp [BaseNF.eval, BaseNF.exVar]
  | coe k =>
      dsimp [BaseNF.eval, BaseNF.exVar]; split_ifs with hk; · simp
      have hlt : k < negOne := lt_of_le_of_ne (le_negOne k) hk
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_imp,
        decide_eq_true_eq, decide_eq_false_iff_not, BaseClause.eval]
      constructor
      · rintro ⟨_, ⟨c, ⟨hc, hdisj⟩, rfl⟩, hp, hn⟩
        refine ⟨if x ∈ c.pos then k else negOne, c, hc, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
        · by_cases hux : u = x
          · subst hux; simp [hu]
          · simpa [Function.update_of_ne hux] using
              hp u (List.mem_filter.mpr ⟨hu, bne_iff_ne.mpr hux⟩)
        · by_cases hvx : v = x
          · subst hvx; simp [show v ∉ c.pos from fun h1 ↦ hdisj h1 hv, not_le.mpr hlt]
          · simpa [Function.update_of_ne hvx] using
              hn v (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvx⟩)
      · rintro ⟨a, c, hc, hp, hn⟩
        refine ⟨_, ⟨c, ⟨hc, fun h1 h2 ↦ hn x h2 (hp x h1)⟩, rfl⟩, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
        · rcases List.mem_filter.mp hu with ⟨hu', hux⟩
          simpa [Function.update_of_ne (bne_iff_ne.mp hux)] using hp u hu'
        · rcases List.mem_filter.mp hv with ⟨hv', hvx⟩
          simpa [Function.update_of_ne (bne_iff_ne.mp hvx)] using hn v hv'

private def BaseNF.ofWouldFree : Formula .base → BaseNF
  | .pred n i xs =>
      if h : n = 1 ∧ i = 0 then ⟨false, true, [⟨[xs (h.1 ▸ 0)], []⟩]⟩ else ⟨false, false, []⟩
  | .extra a => nomatch a
  | .neg φ => (ofWouldFree φ).neg
  | .imp φ ψ => (ofWouldFree φ).neg.or (ofWouldFree ψ)
  | .would _ _ => ⟨false, false, []⟩
  | .all x φ => ((ofWouldFree φ).neg.exVar x).neg

private theorem BaseNF.eval_ofWouldFree {φ : Formula .base} (hφ : φ.IsWouldFree)
    (w : ModelKWorld) (g : VarAssignment NegInt) :
    modelK.Satisfies w g φ ↔ (BaseNF.ofWouldFree φ).eval w g := by
  induction φ generalizing g with
  | pred n i xs =>
      rw [modelK_satisfies_pred_iff]; dsimp only [BaseNF.ofWouldFree]; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; cases w using WithBot.recBotCoe with
        | bot => simp [BaseNF.eval]
        | coe k => dsimp [BaseNF.eval]; split_ifs <;> simp [*, le_negOne, BaseClause.eval]
      · cases w using WithBot.recBotCoe with
        | bot => simp [BaseNF.eval]
        | coe k =>
            simp only [BaseNF.eval, WithBot.recBotCoe_coe, Bool.false_eq_true, List.not_mem_nil,
              false_and, exists_false, ite_self, iff_false, not_exists, not_and]
            intro hn hi _ _ _; exact h ⟨hn, hi⟩
  | extra a => nomatch a
  | neg _ ih =>
      rw [Formula.isWouldFree_neg] at hφ
      rw [OrderModel.satisfies_neg, BaseNF.ofWouldFree, BaseNF.eval_neg, ih hφ]
  | imp _ _ ih₁ ih₂ =>
      rw [Formula.isWouldFree_imp] at hφ
      rw [OrderModel.satisfies_imp, BaseNF.ofWouldFree, BaseNF.eval_or, BaseNF.eval_neg,
        ih₁ hφ.1, ih₂ hφ.2]; tauto
  | would _ _ => simp at hφ
  | all x _ ih =>
      rw [Formula.isWouldFree_all] at hφ
      rw [modelK_satisfies_all_iff, BaseNF.ofWouldFree, BaseNF.eval_neg, BaseNF.eval_exVar]
      simp only [BaseNF.eval_neg]; push Not; exact forall_congr' fun _ ↦ ih hφ _

private theorem BaseNF.truthSet_eq_flatMap {φ : Formula .base} {g : VarAssignment NegInt}
    (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) (f : BaseClause → List (Formula .base))
    (hf : ∀ c w, (∃ d ∈ f c, modelK.Satisfies w g d) ↔
      ∃ k : NegInt, k ≠ negOne ∧ w = (k : WithBot NegInt) ∧ c.eval k g) :
    ∃ cs : List BaseClause, ∃ bTop : Bool, modelK.truthSet φ g = modelK.truthSet (Formula.disjList
      (if bTop then Formula.all 0 (.predF 0) :: cs.flatMap f else cs.flatMap f)) g := by
  rcases modelK_exists_wouldFree_eq_truthSet hφ with ⟨ψ, hψwf, hts⟩
  let nf := BaseNF.ofWouldFree ψ
  have hbot : nf.bBot = false := by
    have hψbot : ¬ modelK.Satisfies (⊥ : ModelKWorld) g ψ := fun h ↦
      hφ ((OrderModel.mem_truthSet_iff modelK).mp
        (hts.symm ▸ (OrderModel.mem_truthSet_iff modelK).mpr h))
    simpa [BaseNF.eval] using (BaseNF.eval_ofWouldFree hψwf (⊥ : ModelKWorld) g).not.mp hψbot
  refine ⟨nf.cs, nf.bTop, hts.trans ?_⟩
  ext w; rw [OrderModel.mem_truthSet_iff, OrderModel.mem_truthSet_iff,
    BaseNF.eval_ofWouldFree hψwf, modelK_satisfies_disjList_iff]; change nf.eval w g ↔ _
  have hmid : (∃ d ∈ nf.cs.flatMap f, modelK.Satisfies w g d) ↔
      ∃ k : NegInt, k ≠ negOne ∧ w = (k : WithBot NegInt) ∧ ∃ c ∈ nf.cs, c.eval k g := by
    simp only [List.mem_flatMap]; constructor
    · rintro ⟨d, ⟨c, hc, hd⟩, hs⟩
      rcases (hf c w).mp ⟨d, hd, hs⟩ with ⟨k, hk, hw, hev⟩; exact ⟨k, hk, hw, c, hc, hev⟩
    · rintro ⟨k, hk, hw, c, hc, hev⟩
      rcases (hf c w).mpr ⟨k, hk, hw, hev⟩ with ⟨d, hd, hs⟩; exact ⟨d, ⟨c, hc, hd⟩, hs⟩
  by_cases htop : nf.bTop
  · simp only [htop, ↓reduceIte, List.mem_cons, exists_eq_or_imp,
      modelK_satisfies_all_predF_iff, hmid]
    cases w using WithBot.recBotCoe with
    | bot => simp [BaseNF.eval, hbot]
    | coe k =>
        dsimp [BaseNF.eval]; rw [htop]; split_ifs with hk
        · subst hk; simp
        · simp only [WithBot.coe_inj, hk, false_or]
          exact ⟨fun h ↦ ⟨k, hk, rfl, h⟩, fun ⟨_, _, heq, h⟩ ↦ heq ▸ h⟩
  · have htop' : nf.bTop = false := Bool.eq_false_iff.mpr htop
    simp only [htop', Bool.false_eq_true, ↓reduceIte, hmid]
    cases w using WithBot.recBotCoe with
    | bot => simp [BaseNF.eval, hbot]
    | coe k =>
        dsimp [BaseNF.eval]; rw [htop']; split_ifs with hk
        · subst hk; simp only [WithBot.coe_inj, false_iff]; rintro ⟨_, hne, heq, _⟩
          exact hne heq.symm
        · simp only [WithBot.coe_inj]
          exact ⟨fun h ↦ ⟨k, hk, rfl, h⟩, fun ⟨_, _, heq, h⟩ ↦ heq ▸ h⟩

private def clauseToDNFDisjunct : BaseClause → Formula .base
  | ⟨[], []⟩ => (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0)))
  | ⟨[], y :: ys⟩ =>
      (Formula.conjList ((y :: ys).map fun u ↦ .neg (.predF u))).and (.ex 0 (.predF 0))
  | ⟨x :: xs, []⟩ => (Formula.conjList ((x :: xs).map Formula.predF)).and (.ex 0 (.neg (.predF 0)))
  | ⟨x :: xs, y :: ys⟩ =>
      (Formula.conjList ((x :: xs).map Formula.predF)).and
        (Formula.conjList ((y :: ys).map fun u ↦ .neg (.predF u)))

private theorem satisfies_clauseToDNFDisjunct_iff (c : BaseClause) (w : ModelKWorld)
    (g : VarAssignment NegInt) : modelK.Satisfies w g (clauseToDNFDisjunct c) ↔
      ∃ k : NegInt, k ≠ negOne ∧ w = (k : WithBot NegInt) ∧ c.eval k g := by
  cases w using WithBot.recBotCoe with
  | bot => rcases c with ⟨_ | ⟨x, xs⟩, _ | ⟨y, ys⟩⟩ <;> simp [clauseToDNFDisjunct]
  | coe k =>
      rcases c with ⟨_ | ⟨x, xs⟩, _ | ⟨y, ys⟩⟩ <;> dsimp [clauseToDNFDisjunct] <;>
        simp only [OrderModel.satisfies_and, modelK_satisfies_conjList_iff, List.mem_map,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, OrderModel.satisfies_neg,
          modelK_satisfies_predF_coe, modelK_satisfies_ex_predF_iff,
          modelK_satisfies_ex_neg_predF_iff, ne_eq, WithBot.coe_ne_bot, not_false_eq_true,
          WithBot.coe_inj, BaseClause.eval, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          true_and, and_true]
      · exact ⟨fun hk ↦ ⟨_, hk, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩
      · exact ⟨fun h ↦ ⟨k, fun hk ↦ h y List.mem_cons_self (hk ▸ le_negOne _), rfl, h⟩,
          fun ⟨_, _, heq, h⟩ ↦ heq ▸ h⟩
      · exact ⟨fun ⟨hp, hk⟩ ↦ ⟨_, hk, rfl, hp⟩, fun ⟨_, hk, heq, hp⟩ ↦ ⟨heq ▸ hp, heq ▸ hk⟩⟩
      · exact ⟨fun h ↦ ⟨k, fun hk ↦ h.2 y List.mem_cons_self (hk ▸ le_negOne _), rfl, h⟩,
          fun ⟨_, _, heq, h⟩ ↦ heq ▸ h⟩

/-- **Claim 5** (`\label{into-dnf}`, `main.tex` line 1114): every base formula $\phi$ false at
$-\infty$ under `g` is $\mathcal{K}$-equivalent under `g` to a disjunction of `IsModelKDNFDisjunct`
formulas. -/
theorem modelK_into_dnf {φ : Formula .base} {g : VarAssignment NegInt}
    (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) :
    ∃ ds : List (Formula .base), (∀ d ∈ ds, IsModelKDNFDisjunct d) ∧
      modelK.truthSet φ g = modelK.truthSet (Formula.disjList ds) g := by
  rcases BaseNF.truthSet_eq_flatMap hφ (fun c ↦ [clauseToDNFDisjunct c])
    (fun c w ↦ by simp [satisfies_clauseToDNFDisjunct_iff]) with ⟨cs, bTop, hts⟩
  have hmem : ∀ c : BaseClause, IsModelKDNFDisjunct (clauseToDNFDisjunct c) := by
    rintro ⟨_ | ⟨x, xs⟩, _ | ⟨y, ys⟩⟩
    exacts [Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inl ⟨y :: ys, rfl⟩)),
      Or.inr (Or.inl ⟨x :: xs, by simp, rfl⟩), Or.inl ⟨x :: xs, y :: ys, by simp, rfl⟩]
  refine ⟨_, fun d hd ↦ ?_, hts⟩; split_ifs at hd
  · rcases List.mem_cons.mp hd with rfl | hd'
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rcases List.mem_flatMap.mp hd' with ⟨c, _, hc⟩; exact (List.mem_singleton.mp hc) ▸ hmem c
  · rcases List.mem_flatMap.mp hd with ⟨c, _, hc⟩; exact (List.mem_singleton.mp hc) ▸ hmem c

/-- Literal disjunct shapes of Claim 5 (`\label{into-dnf}`, `main.tex` lines 1115–1123),
permitting $n, m \ge 0$ (`xs = []`) in the first two disjunct schemas. -/
def IsModelKDNFDisjunctLiteral (d : Formula .base) : Prop :=
  (∃ xs ys : List ℕ,
    d = (Formula.conjList (xs.map Formula.predF)).and
      (Formula.conjList (ys.map fun y ↦ .neg (.predF y)))) ∨
  (∃ xs : List ℕ,
    d = (Formula.conjList (xs.map Formula.predF)).and (.ex 0 (.neg (.predF 0)))) ∨
  (∃ xs : List ℕ,
    d = (Formula.conjList (xs.map fun x ↦ .neg (.predF x))).and (.ex 0 (.predF 0))) ∨
  d = (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0))) ∨
  d = Formula.all 0 (.predF 0)

theorem isModelKDNFDisjunctLiteral_def (d : Formula .base) :
    IsModelKDNFDisjunctLiteral d =
      ((∃ xs ys : List ℕ,
          d = (Formula.conjList (xs.map Formula.predF)).and
            (Formula.conjList (ys.map fun y ↦ .neg (.predF y)))) ∨
        (∃ xs : List ℕ,
          d = (Formula.conjList (xs.map Formula.predF)).and (.ex 0 (.neg (.predF 0)))) ∨
        (∃ xs : List ℕ,
          d = (Formula.conjList (xs.map fun x ↦ .neg (.predF x))).and (.ex 0 (.predF 0))) ∨
        d = (Formula.ex 0 (.predF 0)).and (.ex 0 (.neg (.predF 0))) ∨
        d = Formula.all 0 (.predF 0)) := by rfl

/-- Every strengthened `IsModelKDNFDisjunct` satisfies `IsModelKDNFDisjunctLiteral`. -/
theorem IsModelKDNFDisjunct.toLiteral {d : Formula .base} (h : IsModelKDNFDisjunct d) :
    IsModelKDNFDisjunctLiteral d := by
  rw [isModelKDNFDisjunct_def] at h
  rw [isModelKDNFDisjunctLiteral_def]
  rcases h with ⟨xs, ys, _, rfl⟩ | ⟨xs, _, rfl⟩ | h
  · exact Or.inl ⟨xs, ys, rfl⟩
  · exact Or.inr (Or.inl ⟨xs, rfl⟩)
  · exact Or.inr (Or.inr h)

/-- Literal **Claim 5** (`\label{into-dnf}`, `main.tex` lines 1114–1123): follows directly from
`modelK_into_dnf` via `IsModelKDNFDisjunct.toLiteral`. -/
theorem modelK_into_dnf_literal {φ : Formula .base} {g : VarAssignment NegInt}
    (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) :
    ∃ ds : List (Formula .base), (∀ d ∈ ds, IsModelKDNFDisjunctLiteral d) ∧
      modelK.truthSet φ g = modelK.truthSet (Formula.disjList ds) g := by
  rcases modelK_into_dnf hφ with ⟨ds, hds, hts⟩
  exact ⟨ds, fun d hd ↦ (hds d hd).toLiteral, hts⟩

/-- **Claim 6** (`\label{observation}`, `main.tex` line 1152): if $g(y) \le g(x)$, then
$\mathcal{K}, w, g \Vdash F(x) \supset F(y)$ at every world $w$. -/
theorem modelK_valid_imp_predF_of_le {s : LangSig} {g : VarAssignment NegInt} {x y : ℕ}
    (h : g y ≤ g x) (w : ModelKWorld) :
    modelK.Satisfies w g (.imp (.predF x) (.predF y) : Formula s) := by
  cases w using WithBot.recBotCoe with
  | bot => simp
  | coe _ =>
      simp only [OrderModel.satisfies_imp, modelK_satisfies_predF_coe]; exact le_trans h

/-- Permitted boundary disjunct shapes for Claim 7 (`\label{boundary}`, `main.tex` lines
1163–1166). -/
def IsModelKBoundaryDisjunct (g : VarAssignment NegInt) (d : Formula .base) : Prop :=
  (∃ x y : ℕ, (g x).1 < -1 ∧ (g y).1 = (g x).1 + 1 ∧
    d = (Formula.predF x).and (.neg (.predF y))) ∨
  d = Formula.all 0 (.predF 0) ∨
  (∃ x : ℕ, d = (Formula.neg (.predF x)).and (.ex 0 (.predF 0)))

theorem isModelKBoundaryDisjunct_def (g : VarAssignment NegInt) (d : Formula .base) :
    IsModelKBoundaryDisjunct g d =
      ((∃ x y : ℕ, (g x).1 < -1 ∧ (g y).1 = (g x).1 + 1 ∧
          d = (Formula.predF x).and (.neg (.predF y))) ∨
        d = Formula.all 0 (.predF 0) ∨
        (∃ x : ℕ, d = (Formula.neg (.predF x)).and (.ex 0 (.predF 0)))) := by rfl

private def listMinNeg (g : VarAssignment NegInt) : List ℕ → NegInt
  | [] => negOne | y :: ys => min (g y) (listMinNeg g ys)

private theorem lt_listMinNeg_iff (g : VarAssignment NegInt) (ys : List ℕ) (k : NegInt) :
    k < listMinNeg g ys ↔ k ≠ negOne ∧ ∀ y ∈ ys, ¬ g y ≤ k := by
  induction ys with
  | nil => simp [listMinNeg, lt_iff_le_and_ne, le_negOne]
  | cons _ _ ih =>
      simp only [listMinNeg, lt_min_iff, ih, List.mem_cons, forall_eq_or_imp, not_le]; tauto

private def listMaxNeg (g : VarAssignment NegInt) : ℕ → List ℕ → NegInt
  | x, [] => g x | x, u :: us => max (g x) (listMaxNeg g u us)

private theorem listMaxNeg_le_iff (g : VarAssignment NegInt) (x : ℕ) (xs : List ℕ) (k : NegInt) :
    listMaxNeg g x xs ≤ k ↔ ∀ u ∈ x :: xs, g u ≤ k := by
  induction xs generalizing x with
  | nil => simp [listMaxNeg] | cons _ _ ih => simp [listMaxNeg, max_le_iff, ih]

private noncomputable def clauseToBoundaryDisjuncts {g : VarAssignment NegInt}
    (hg : Function.Surjective g) : BaseClause → List (Formula .base)
  | ⟨[], ys⟩ =>
      [(Formula.neg (.predF (Classical.choose (hg (listMinNeg g ys))))).and (.ex 0 (.predF 0))]
  | ⟨x :: xs, ys⟩ =>
      let lo := listMaxNeg g x xs; let hi := listMinNeg g ys
      if lo < hi then (List.range (hi.1 - lo.1).toNat).map fun (m : ℕ) ↦
        (Formula.predF (Classical.choose (hg ⟨min (lo.1 + m) (-2), by omega⟩))).and
          (.neg (.predF (Classical.choose (hg ⟨min (lo.1 + m) (-2) + 1, by omega⟩))))
      else []

private theorem satisfies_clauseToBoundaryDisjuncts_iff {g : VarAssignment NegInt}
    (hg : Function.Surjective g) (c : BaseClause) (w : ModelKWorld) :
    (∃ d ∈ clauseToBoundaryDisjuncts hg c, modelK.Satisfies w g d) ↔
      ∃ k : NegInt, k ≠ negOne ∧ w = (k : WithBot NegInt) ∧ c.eval k g := by
  rcases c with ⟨_ | ⟨x, xs⟩, ys⟩
  · dsimp [clauseToBoundaryDisjuncts]; cases w using WithBot.recBotCoe with
    | bot => simp
    | coe k =>
        simp only [List.mem_singleton, exists_eq_left, OrderModel.satisfies_and,
          OrderModel.satisfies_neg, modelK_satisfies_predF_coe,
          Classical.choose_spec (hg (listMinNeg g ys)), modelK_satisfies_ex_predF_iff, ne_eq,
          WithBot.coe_ne_bot, not_false_eq_true, and_true, WithBot.coe_inj, BaseClause.eval,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and, not_le, lt_listMinNeg_iff]
        exact ⟨fun ⟨hne, hn⟩ ↦ ⟨k, hne, rfl, hn⟩, fun ⟨_, hne, heq, hn⟩ ↦ ⟨heq ▸ hne, heq ▸ hn⟩⟩
  · dsimp only [clauseToBoundaryDisjuncts]
    set lo := listMaxNeg g x xs; set hi := listMinNeg g ys; split_ifs with hlt
    · cases w using WithBot.recBotCoe with
      | bot => simp [List.mem_map]
      | coe k =>
          have hhi_le : hi.1 ≤ -1 := le_negOne hi; have hk_le : k.1 ≤ -1 := le_negOne k
          have hlohi : lo.1 < hi.1 := hlt
          simp only [List.mem_map, WithBot.coe_inj, BaseClause.eval]; constructor
          · rintro ⟨_, ⟨m, hm, rfl⟩, hsat⟩
            have hm' : m < (hi.1 - lo.1).toNat := by simpa [lo, hi, List.mem_range] using hm
            rw [OrderModel.satisfies_and, OrderModel.satisfies_neg, modelK_satisfies_predF_coe,
              modelK_satisfies_predF_coe, Classical.choose_spec (hg _),
              Classical.choose_spec (hg _)] at hsat
            change min (lo.1 + (m : ℤ)) (-2) ≤ k.1 ∧ ¬ min (lo.1 + (m : ℤ)) (-2) + 1 ≤ k.1 at hsat
            exact ⟨k, ((lt_listMinNeg_iff g ys k).mp (show k < hi by change k.1 < hi.1; omega)).1,
              rfl, (listMaxNeg_le_iff g x xs k).mp (show lo ≤ k by change lo.1 ≤ k.1; omega),
              ((lt_listMinNeg_iff g ys k).mp (show k < hi by change k.1 < hi.1; omega)).2⟩
          · rintro ⟨_, hne, rfl, hp, hn⟩
            have h1 : lo.1 ≤ k.1 := (listMaxNeg_le_iff g x xs k).mpr hp
            have h2 : k.1 < hi.1 := (lt_listMinNeg_iff g ys k).mpr ⟨hne, hn⟩
            refine ⟨_, ⟨(k.1 - lo.1).toNat, by simpa [lo, hi, List.mem_range] using
              show (k.1 - lo.1).toNat < (hi.1 - lo.1).toNat by omega, rfl⟩, ?_⟩
            rw [OrderModel.satisfies_and, OrderModel.satisfies_neg, modelK_satisfies_predF_coe,
              modelK_satisfies_predF_coe, Classical.choose_spec (hg _),
              Classical.choose_spec (hg _)]
            change min (lo.1 + ((k.1 - lo.1).toNat : ℤ)) (-2) ≤ k.1 ∧
              ¬ min (lo.1 + ((k.1 - lo.1).toNat : ℤ)) (-2) + 1 ≤ k.1; omega
    · cases w using WithBot.recBotCoe with
      | bot => simp
      | coe k =>
          simp only [List.not_mem_nil, false_and, exists_false, WithBot.coe_inj, BaseClause.eval,
            false_iff, not_exists, not_and]; intro _ hne rfl hp hn
          exact hlt (lt_of_le_of_lt ((listMaxNeg_le_iff g x xs k).mpr hp)
            ((lt_listMinNeg_iff g ys k).mpr ⟨hne, hn⟩))

/-- **Claim 7** (`\label{boundary}`, `main.tex` line 1160): under a surjective variable assignment
`g`, every base formula $\phi$ false at $-\infty$ is $\mathcal{K}$-equivalent under `g` to a
disjunction of `IsModelKBoundaryDisjunct g` formulas. -/
theorem modelK_boundary {φ : Formula .base} {g : VarAssignment NegInt}
    (hg : Function.Surjective g) (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ) :
    ∃ ds : List (Formula .base), (∀ d ∈ ds, IsModelKBoundaryDisjunct g d) ∧
      modelK.truthSet φ g = modelK.truthSet (Formula.disjList ds) g := by
  rcases BaseNF.truthSet_eq_flatMap hφ (clauseToBoundaryDisjuncts hg)
    (satisfies_clauseToBoundaryDisjuncts_iff hg) with ⟨cs, bTop, hts⟩
  have hmem : ∀ c d, d ∈ clauseToBoundaryDisjuncts hg c → IsModelKBoundaryDisjunct g d := by
    rintro ⟨_ | ⟨x, xs⟩, ys⟩ d hd
    · rcases List.mem_singleton.mp hd with rfl; exact Or.inr (Or.inr ⟨_, rfl⟩)
    · dsimp only [clauseToBoundaryDisjuncts] at hd; split_ifs at hd
      · rcases List.mem_map.mp hd with ⟨m, _, rfl⟩; refine Or.inl ⟨_, _, ?_, ?_, rfl⟩
        · rw [Classical.choose_spec (hg _)]; change min _ (-2) < -1; omega
        · rw [Classical.choose_spec (hg _), Classical.choose_spec (hg _)]
      · nomatch hd
  refine ⟨_, fun d hd ↦ ?_, hts⟩; split_ifs at hd
  · rcases List.mem_cons.mp hd with rfl | hd'
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_flatMap.mp hd' with ⟨c, _, hc⟩; exact hmem c d hc
  · rcases List.mem_flatMap.mp hd with ⟨c, _, hc⟩; exact hmem c d hc

private def IsRayOrMinSet (S : Set ModelKWorld) : Prop :=
  (⊥ : ModelKWorld) ∉ S ∧
    ((∃ c : NegInt, ∀ k : NegInt, k < c → (k : WithBot NegInt) ∈ S) ∨
      (∀ w : ModelKWorld, w ∉ S) ∨
      (∃ m : NegInt, (m : WithBot NegInt) ∈ S ∧ ∀ w ∈ S, (m : WithBot NegInt) ≤ w))

private theorem isRayOrMinSet_boundary_disjunct {g : VarAssignment NegInt} {d : Formula .base}
    (hd : IsModelKBoundaryDisjunct g d) :
    IsRayOrMinSet {w : ModelKWorld | modelK.Satisfies w g d} := by
  rcases hd with ⟨x, y, hgx, hgy, rfl⟩ | rfl | ⟨x, rfl⟩
  · refine ⟨by simp, Or.inr (Or.inr ⟨g x, ?_, fun w hw ↦ ?_⟩)⟩
    · change modelK.Satisfies (g x : WithBot NegInt) g _
      simp only [OrderModel.satisfies_and, OrderModel.satisfies_neg,
        modelK_satisfies_predF_coe, le_rfl, true_and, not_le]; change (g x).1 < (g y).1; omega
    · cases w using WithBot.recBotCoe with
      | bot => simp at hw
      | coe k =>
          change modelK.Satisfies (k : WithBot NegInt) g _ at hw
          rw [OrderModel.satisfies_and, modelK_satisfies_predF_coe] at hw
          exact WithBot.coe_le_coe.mpr hw.1
  · refine ⟨fun h ↦ by
        change modelK.Satisfies (⊥ : ModelKWorld) g _ at h
        rw [modelK_satisfies_all_predF_iff] at h; exact WithBot.bot_ne_coe h,
      Or.inr (Or.inr ⟨negOne, ?_, fun w hw ↦ ?_⟩)⟩
    · change modelK.Satisfies (negOne : WithBot NegInt) g _; rw [modelK_satisfies_all_predF_iff]
    · change modelK.Satisfies w g _ at hw; rw [modelK_satisfies_all_predF_iff] at hw; rw [hw]
  · refine ⟨fun h ↦ by
        change modelK.Satisfies (⊥ : ModelKWorld) g _ at h
        rw [OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff] at h; exact h.2 rfl,
      Or.inl ⟨g x, fun k hk ↦ ?_⟩⟩
    change modelK.Satisfies (k : WithBot NegInt) g _
    rw [OrderModel.satisfies_and, OrderModel.satisfies_neg, modelK_satisfies_predF_coe,
      modelK_satisfies_ex_predF_iff]; exact ⟨not_le.mpr hk, WithBot.coe_ne_bot⟩

private theorem isRayOrMinSet_boundary_disjList {g : VarAssignment NegInt}
    {ds : List (Formula .base)} (hds : ∀ d ∈ ds, IsModelKBoundaryDisjunct g d) :
    IsRayOrMinSet {w : ModelKWorld | modelK.Satisfies w g (Formula.disjList ds)} := by
  induction ds with
  | nil => exact ⟨by simp, Or.inr (Or.inl fun w ↦ by simp)⟩
  | cons d ds ih =>
      rcases ih (fun d' hd' ↦ hds d' (List.mem_cons_of_mem _ hd')) with ⟨hbot₂, hclass₂⟩
      rcases isRayOrMinSet_boundary_disjunct (hds d List.mem_cons_self) with ⟨hbot₁, hclass₁⟩
      have heq : {w : ModelKWorld | modelK.Satisfies w g (Formula.disjList (d :: ds))} =
          {w : ModelKWorld | modelK.Satisfies w g d} ∪
            {w : ModelKWorld | modelK.Satisfies w g (Formula.disjList ds)} := by ext w; simp
      rw [heq]; refine ⟨fun h ↦ h.elim hbot₁ hbot₂, ?_⟩
      rcases hclass₁ with ⟨c₁, hc₁⟩ | hempty₁ | ⟨m₁, hm₁, hmin₁⟩
      · exact Or.inl ⟨c₁, fun k hk ↦ Or.inl (hc₁ k hk)⟩
      · rcases hclass₂ with ⟨c₂, hc₂⟩ | hempty₂ | ⟨m₂, hm₂, hmin₂⟩
        · exact Or.inl ⟨c₂, fun k hk ↦ Or.inr (hc₂ k hk)⟩
        · exact Or.inr (Or.inl fun w hw ↦ hw.elim (hempty₁ w) (hempty₂ w))
        · exact Or.inr (Or.inr ⟨m₂, Or.inr hm₂,
            fun w hw ↦ hw.elim (absurd · (hempty₁ w)) (hmin₂ w)⟩)
      · rcases hclass₂ with ⟨c₂, hc₂⟩ | hempty₂ | ⟨m₂, hm₂, hmin₂⟩
        · exact Or.inl ⟨c₂, fun k hk ↦ Or.inr (hc₂ k hk)⟩
        · exact Or.inr (Or.inr ⟨m₁, Or.inl hm₁,
            fun w hw ↦ hw.elim (hmin₁ w) (absurd · (hempty₂ w))⟩)
        · exact Or.inr (Or.inr ⟨min m₁ m₂,
            by rcases min_choice m₁ m₂ with hm | hm <;> rw [hm]; exacts [Or.inl hm₁, Or.inr hm₂],
            fun w hw ↦ hw.elim
              (fun h ↦ le_trans (WithBot.coe_le_coe.mpr (min_le_left _ _)) (hmin₁ w h))
              (fun h ↦ le_trans (WithBot.coe_le_coe.mpr (min_le_right _ _)) (hmin₂ w h))⟩)

/-- Reusable conditional-excluded-middle engine at $-\infty$: whenever $\phi$ (false at $-\infty$)
and $\psi \wedge \exists x_0\,F(x_0)$ are each $\mathcal{K}$-equivalent under `g` to boundary
disjunctions, $\mathcal{K}, -\infty, g \Vdash (\phi > \psi) \vee (\phi > \neg\psi)$. -/
theorem modelK_cem_bot_of_boundary {s : LangSig} {g : VarAssignment NegInt}
    {φ ψ : Formula s} (hφ : ¬ modelK.Satisfies (⊥ : ModelKWorld) g φ)
    (hbφ : ∃ ds : List (Formula .base), (∀ d ∈ ds, IsModelKBoundaryDisjunct g d) ∧
      ∀ w : ModelKWorld, modelK.Satisfies w g φ ↔ modelK.Satisfies w g (Formula.disjList ds))
    (hbψ : ∃ ds : List (Formula .base), (∀ d ∈ ds, IsModelKBoundaryDisjunct g d) ∧
      ∀ w : ModelKWorld, modelK.Satisfies w g (ψ.and (.ex 0 (.predF 0))) ↔
        modelK.Satisfies w g (Formula.disjList ds)) :
    modelK.Satisfies (⊥ : ModelKWorld) g ((Formula.would φ ψ).or (.would φ (.neg ψ))) := by
  rcases hbφ with ⟨dsφ, hdsφ, heqφ⟩; rcases hbψ with ⟨dsψ, hdsψ, heqψ⟩
  have hψ_coe : ∀ k : NegInt, modelK.Satisfies (k : WithBot NegInt) g ψ ↔
      modelK.Satisfies (k : WithBot NegInt) g (Formula.disjList dsψ) := fun k ↦ by
    have := heqψ k
    rwa [OrderModel.satisfies_and, modelK_satisfies_ex_predF_iff,
      and_iff_left WithBot.coe_ne_bot] at this
  rcases isRayOrMinSet_boundary_disjList hdsφ with ⟨_, hclassφ⟩
  rcases isRayOrMinSet_boundary_disjList hdsψ with ⟨_, hclassψ⟩
  rw [OrderModel.satisfies_or, modelK_satisfies_would_bot_iff, modelK_satisfies_would_bot_iff]
  rcases hclassφ with ⟨cφ, hrayφ⟩ | hemptyφ | ⟨mφ, hmφ, hminφ⟩
  · rcases hclassψ with ⟨cψ, hrayψ⟩ | hemptyψ | ⟨mψ, _, hminψ⟩
    · left; refine Or.inr ⟨((min (predNeg cφ) (predNeg cψ) : NegInt) : WithBot NegInt),
        (heqφ _).mpr (hrayφ _ (lt_of_le_of_lt (min_le_left _ _) (predNeg_lt cφ))),
        fun y hyφ hyle ↦ ?_⟩
      cases y using WithBot.recBotCoe with
      | bot => exact absurd hyφ hφ
      | coe k =>
          rw [WithBot.coe_le_coe] at hyle
          exact (hψ_coe k).mpr
            (hrayψ k (lt_of_le_of_lt (le_trans hyle (min_le_right _ _)) (predNeg_lt cψ)))
    · right; refine Or.inr ⟨(predNeg cφ : WithBot NegInt),
        (heqφ _).mpr (hrayφ _ (predNeg_lt cφ)), fun y hyφ _ ↦ ?_⟩
      cases y using WithBot.recBotCoe with
      | bot => exact absurd hyφ hφ
      | coe k => rw [OrderModel.satisfies_neg, hψ_coe]; exact hemptyψ k
    · right; refine Or.inr ⟨((min (predNeg cφ) (predNeg mψ) : NegInt) : WithBot NegInt),
        (heqφ _).mpr (hrayφ _ (lt_of_le_of_lt (min_le_left _ _) (predNeg_lt cφ))),
        fun y hyφ hyle ↦ ?_⟩
      cases y using WithBot.recBotCoe with
      | bot => exact absurd hyφ hφ
      | coe k =>
          rw [WithBot.coe_le_coe] at hyle; rw [OrderModel.satisfies_neg, hψ_coe]; intro hkψ
          exact not_lt_of_ge (WithBot.coe_le_coe.mp (hminψ k hkψ))
            (lt_of_le_of_lt (le_trans hyle (min_le_right _ _)) (predNeg_lt mψ))
  · exact Or.inl (Or.inl fun w hw ↦ hemptyφ w ((heqφ w).mp hw))
  · by_cases hmψ : modelK.Satisfies (mφ : WithBot NegInt) g ψ
    · exact Or.inl (Or.inr ⟨mφ, (heqφ mφ).mpr hmφ, fun y hyφ hyle ↦
        (le_antisymm hyle (hminφ y ((heqφ y).mp hyφ))) ▸ hmψ⟩)
    · refine Or.inr (Or.inr ⟨mφ, (heqφ mφ).mpr hmφ, fun y hyφ hyle ↦ ?_⟩)
      rw [le_antisymm hyle (hminφ y ((heqφ y).mp hyφ)), OrderModel.satisfies_neg]; exact hmψ

/-- **Claim 8** (`\label{with-cem}`, `main.tex` line 1212): $\mathsf{CEM}$ holds throughout
$\mathcal{K}$ for all base formulas $\phi, \psi : \mathrm{Formula}\ .base$. -/
theorem modelK_valid_cem_base (φ ψ : Formula .base) :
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
        rcases modelK_boundary hg' hφ with ⟨dsφ, hdsφ, htsφ⟩
        rcases modelK_boundary hg' hψ_bot with ⟨dsψ, hdsψ, htsψ⟩
        refine modelK_cem_bot_of_boundary hφ ⟨dsφ, hdsφ, fun w ↦ ?_⟩ ⟨dsψ, hdsψ, fun w ↦ ?_⟩ <;>
          [rw [← OrderModel.mem_truthSet_iff, htsφ, OrderModel.mem_truthSet_iff];
           rw [← OrderModel.mem_truthSet_iff, htsψ, OrderModel.mem_truthSet_iff]]

/-- Soundness of the outer-modal Barcan system $\mathsf{QC2}_{\Box\mathrm{BF}}$ in $\mathcal{K}$. -/
theorem modelK_valid_qc2ModalBF {φ : Formula .base} (h : QC2ModalBFProves φ) :
    modelK.ValidInModel φ := by
  induction h with
  | pl hp =>
      rw [OrderModel.validInModel_def]
      exact fun w g ↦ modelK.satisfies_of_isTautologyInstance w g hp
  | idAx α => exact modelK_valid_idAx α
  | cso α β γ => exact modelK_valid_cso α β γ
  | cen α β => exact modelK_valid_cen α β
  | cem α β => exact modelK_valid_cem_base α β
  | allElim x y α => exact modelK_valid_allElim x y α
  | modalBarcan x α => exact modelK_valid_modalBarcan x α
  | mp _ _ ih₁ ih₂ => exact modelK_valid_mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact modelK_valid_cnec α ψs χ ih
  | allIntro hyψ hyφ _ ih => exact modelK_valid_allIntro hyψ hyφ ih

/-- **Proposition 3** (`\label{counter-model}`, `main.tex` line 871, for
$\mathsf{QC2}_{\Box\mathrm{BF}}$): $\mathsf{QC2}_{\Box\mathrm{BF}} \nvdash \neg\mathsf{DS}$. -/
theorem not_qc2ModalBFProves_neg_dsFormula : ¬ QC2ModalBFProves (.neg dsFormula) := fun h ↦
  let hval := (OrderModel.validInModel_def modelK _).mp (modelK_valid_qc2ModalBF h)
  (OrderModel.satisfies_neg _ _ _ _).mp (hval (⊥ : ModelKWorld) (fun _ ↦ negOne))
    (modelK_satisfies_dsFormula (fun _ ↦ negOne))

end Papers.arxiv_2602_04073
