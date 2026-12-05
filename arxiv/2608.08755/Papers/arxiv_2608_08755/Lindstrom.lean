module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litan Kumar Das, "A Lindström Theorem for
   Fitting's Modal Logic over a Finite Heyting Algebra", arXiv:2608.08755,
   https://arxiv.org/abs/2608.08755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.BooleanAlgebra.Basic
public import Papers.arxiv_2608_08755.SaturatedExtension

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Max

/-!
# Lindström Maximality and Exact-Value Definability

This module formalizes Section 5 (`sec:lindstrom`) of Litan Kumar Das, *"A Lindström Theorem for
Fitting's Modal Logic over a Finite Heyting Algebra"* (`arXiv:2608.08755`), together with
non-degenerate intended-domain joint-hypothesis witnesses over a non-linear, non-Boolean finite
Heyting algebra, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2608_08755.decision_lemma` (`lem:decision`): Boolean-test splitting preserving
  non-definability in `FML_L`.
* `Papers.arxiv_2608_08755.lindstrom_maximality` (`thm:lindstrom`): every abstract extension
  of `FML_L` that is compact, has the Tarski Union Property, and is strongly invariant under
  bisimulation is `1`-expressively equivalent to `FML_L`.
* `Papers.arxiv_2608_08755.exact_value_definability` (`cor:value-fibres`): every exact-value
  fibre `{(M, x) | ⟦φ⟧_M(x) = ℓ}` of an extension formula `φ` is definable in `FML_L`.
* `Papers.arxiv_2608_08755.nonLinearNonBoolean_joint_witness`: joint non-vacuity witness on
  a 6-element non-linear, non-Boolean finite Heyting algebra.
-/

public section

namespace Papers.arxiv_2608_08755

universe u

/-! ### Lemma 4: Decision lemma (`lem:decision`, `main.tex:1188-1261`) -/

section DecisionLemma

variable {L : Type u} [HeytingAlgebra L] [Finite L]

/-- **Lemma 4 (`lem:decision`, `main.tex:1188-1261`)**: Decision lemma. If `χ ∈ L_ext(τ)` is not
`1`-equivalent to any `FML_L(τ)`-formula and `ψ ∈ FML_L(τ)`, then at least one of `χ ∧ D ψ` and
`χ ∧ N ψ` is not `1`-equivalent to any `FML_L(τ)`-formula. -/
theorem decision_lemma
    (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (χ : L_ext.Form τ)
    (hχ : ∀ θ : Formula L τ, ¬ OneEquiv L_ext (fmlExtension L) χ θ)
    (ψ : Formula L τ) :
    (∀ θ : Formula L τ,
      ¬ OneEquiv L_ext (fmlExtension L) (L_ext.and χ (L_ext.ofFML ψ.boolD)) θ) ∨
    (∀ θ : Formula L τ,
      ¬ OneEquiv L_ext (fmlExtension L) (L_ext.and χ (L_ext.ofFML ψ.boolN)) θ) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨θ₁, hθ₁⟩, ⟨θ₀, hθ₀⟩⟩
  refine hχ (θ₁.boolD.or θ₀.boolD)
    ((oneEquiv_iff L_ext (fmlExtension L) χ (θ₁.boolD.or θ₀.boolD)).mpr ?_)
  intro M x
  classical
  have h1 := (oneEquiv_iff L_ext (fmlExtension L) _ θ₁).mp hθ₁ M x
  have h0 := (oneEquiv_iff L_ext (fmlExtension L) _ θ₀).mp hθ₀ M x
  constructor
  · intro hχx
    by_cases hψ : ψ.eval M x = ⊤
    · have hD : L_ext.Models M (L_ext.and χ (L_ext.ofFML ψ.boolD)) x := by
        rw [AbstractExtension.models_iff, L_ext.eval_and, L_ext.eval_ofFML,
          (AbstractExtension.models_iff L_ext M χ x).mp hχx, eval_boolD]
        simp only [hψ, ↓reduceIte, inf_idem]
      have hθ₁x : θ₁.eval M x = ⊤ :=
        (KripkeModel.models_iff M θ₁ x).mp ((fmlExtension_models_iff L M θ₁ x).mp (h1.mp hD))
      rw [fmlExtension_models_iff, KripkeModel.models_iff, Formula.eval_or, eval_boolD]
      simp only [hθ₁x, ↓reduceIte, top_sup_eq]
    · have hN : L_ext.Models M (L_ext.and χ (L_ext.ofFML ψ.boolN)) x := by
        rw [AbstractExtension.models_iff, L_ext.eval_and, L_ext.eval_ofFML,
          (AbstractExtension.models_iff L_ext M χ x).mp hχx, eval_boolN]
        simp only [hψ, ↓reduceIte, inf_idem]
      have hθ₀x : θ₀.eval M x = ⊤ :=
        (KripkeModel.models_iff M θ₀ x).mp ((fmlExtension_models_iff L M θ₀ x).mp (h0.mp hN))
      rw [fmlExtension_models_iff, KripkeModel.models_iff, Formula.eval_or, eval_boolD M θ₀ x]
      simp only [hθ₀x, ↓reduceIte, sup_top_eq]
  · intro hor
    by_cases hL : Nontrivial L
    · rw [fmlExtension_models_iff, KripkeModel.models_iff, Formula.eval_or] at hor
      have hcase : θ₁.eval M x = ⊤ ∨ θ₀.eval M x = ⊤ := by
        by_contra hneither
        push Not at hneither
        rw [eval_boolD, eval_boolD] at hor
        simp only [hneither.1, hneither.2, ↓reduceIte, sup_idem] at hor
        exact bot_ne_top hor
      rcases hcase with hθ₁x | hθ₀x
      · have hD := h1.mpr ((fmlExtension_models_iff L M θ₁ x).mpr
          ((KripkeModel.models_iff M θ₁ x).mpr hθ₁x))
        rw [AbstractExtension.models_iff, L_ext.eval_and, inf_eq_top_iff] at hD
        exact (AbstractExtension.models_iff L_ext M χ x).mpr hD.1
      · have hN := h0.mpr ((fmlExtension_models_iff L M θ₀ x).mpr
          ((KripkeModel.models_iff M θ₀ x).mpr hθ₀x))
        rw [AbstractExtension.models_iff, L_ext.eval_and, inf_eq_top_iff] at hN
        exact (AbstractExtension.models_iff L_ext M χ x).mpr hN.1
    · have _ : Subsingleton L := not_nontrivial_iff_subsingleton.mp hL
      rw [AbstractExtension.models_iff]
      exact Subsingleton.elim _ _

end DecisionLemma

/-! ### Theorem 1: Lindström maximality (`thm:lindstrom`, `main.tex:1262-1470`) -/

section LindstromMaximality

variable {L : Type u} [HeytingAlgebra L] [Finite L]

/-- Recursive state for the decision chain `(F_n, δ_n)` in the proof of Theorem 1
(`main.tex:1281-1302`). -/
private structure DecisionState (L_ext : AbstractExtension.{u} L) {τ₀ : Type u}
    (φ₀ : L_ext.Form τ₀) where
  conj : Formula L τ₀
  not_equiv : ∀ θ : Formula L τ₀,
    ¬ OneEquiv L_ext (fmlExtension L) (L_ext.and φ₀ (L_ext.ofFML conj)) θ

/-- Helper: `(φ₀ ∧ F) ∧ δ` and `φ₀ ∧ (F ∧ δ)` are `1`-equivalent to the same `FML_L`-formulas. -/
private theorem not_equiv_and_assoc (L_ext : AbstractExtension.{u} L) {τ₀ : Type u}
    (φ₀ : L_ext.Form τ₀) (F δ : Formula L τ₀)
    (h : ∀ θ : Formula L τ₀,
      ¬ OneEquiv L_ext (fmlExtension L)
        (L_ext.and (L_ext.and φ₀ (L_ext.ofFML F)) (L_ext.ofFML δ)) θ) :
    ∀ θ : Formula L τ₀,
      ¬ OneEquiv L_ext (fmlExtension L) (L_ext.and φ₀ (L_ext.ofFML (F.and δ))) θ := by
  intro θ heq
  refine h θ ((oneEquiv_iff L_ext (fmlExtension L) _ θ).mpr ?_)
  intro M x
  have heqx := (oneEquiv_iff L_ext (fmlExtension L) _ θ).mp heq M x
  rw [← heqx, AbstractExtension.models_iff, AbstractExtension.models_iff,
    L_ext.eval_and, L_ext.eval_and, L_ext.eval_and, L_ext.eval_ofFML, L_ext.eval_ofFML,
    L_ext.eval_ofFML, Formula.eval_and, inf_assoc]

/-- Finite-signature core of Theorem 1 (`thm:lindstrom`). -/
private theorem lindstrom_finite_sig [Nontrivial L]
    (L_ext : AbstractExtension.{u} L)
    (hComp : L_ext.IsCompact) (hTUP : L_ext.HasTarskiUnionProperty)
    (hBisim : L_ext.IsStronglyBisimInvariant)
    {τ₀ : Type u} [Finite τ₀] (φ₀ : L_ext.Form τ₀) :
    ∃ ψ₀ : Formula L τ₀, OneEquiv L_ext (fmlExtension L) φ₀ ψ₀ := by
  classical
  by_contra hno
  push Not at hno
  -- Step 1: Enumerate the countable set `FML_L(τ₀)`.
  have _ : Countable L := Finite.to_countable
  have _ : Countable τ₀ := Finite.to_countable
  have _ : Nonempty (Formula L τ₀) := ⟨Formula.top⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Formula L τ₀)
  -- Step 2: Recursively choose `δ_n ∈ {D ψ_n, N ψ_n}` and `F_n = ⋀_{i < n} δ_i` (eq. (18)).
  let initState : DecisionState L_ext φ₀ :=
    { conj := Formula.top
      not_equiv := fun θ heq ↦ hno θ <| (oneEquiv_iff L_ext (fmlExtension L) φ₀ θ).mpr fun M x ↦ by
        have hx := (oneEquiv_iff L_ext (fmlExtension L) _ θ).mp heq M x
        rw [← hx, AbstractExtension.models_iff, AbstractExtension.models_iff,
          L_ext.eval_and, L_ext.eval_ofFML, Formula.eval_top, inf_top_eq] }
  let stepChoice : (n : ℕ) → DecisionState L_ext φ₀ →
      Formula L τ₀ × DecisionState L_ext φ₀ := fun n st ↦
    if hD : ∀ θ : Formula L τ₀,
        ¬ OneEquiv L_ext (fmlExtension L)
          (L_ext.and (L_ext.and φ₀ (L_ext.ofFML st.conj)) (L_ext.ofFML (enum n).boolD)) θ then
      ((enum n).boolD,
        ⟨st.conj.and (enum n).boolD, not_equiv_and_assoc L_ext φ₀ st.conj (enum n).boolD hD⟩)
    else
      have hN : ∀ θ : Formula L τ₀,
          ¬ OneEquiv L_ext (fmlExtension L)
            (L_ext.and (L_ext.and φ₀ (L_ext.ofFML st.conj)) (L_ext.ofFML (enum n).boolN)) θ :=
        (decision_lemma L_ext (L_ext.and φ₀ (L_ext.ofFML st.conj)) st.not_equiv
          (enum n)).resolve_left hD
      ((enum n).boolN,
        ⟨st.conj.and (enum n).boolN, not_equiv_and_assoc L_ext φ₀ st.conj (enum n).boolN hN⟩)
  let states : ℕ → DecisionState L_ext φ₀ := Nat.rec initState (fun n st ↦ (stepChoice n st).2)
  let δ : ℕ → Formula L τ₀ := fun n ↦ (stepChoice n (states n)).1
  let F : ℕ → Formula L τ₀ := fun n ↦ (states n).conj
  have hF_inv : ∀ n (θ : Formula L τ₀),
      ¬ OneEquiv L_ext (fmlExtension L) (L_ext.and φ₀ (L_ext.ofFML (F n))) θ :=
    fun n ↦ (states n).not_equiv
  have hδ_cases : ∀ n, δ n = (enum n).boolD ∨ δ n = (enum n).boolN := by
    intro n
    dsimp only [δ, stepChoice]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hF_succ : ∀ n, F (n + 1) = (F n).and (δ n) := by
    intro n
    dsimp only [F, δ, states, stepChoice]
    split_ifs <;> rfl
  have hF_implies_δ : ∀ (M : KripkeModel.{u, u, u} L τ₀) (x : M.W) {m k : ℕ},
      k < m → M.Models (F m) x → M.Models (δ k) x := by
    intro M x m
    induction m with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ m ih =>
      intro k hk hFm
      rw [hF_succ, KripkeModel.models_iff, Formula.eval_and, inf_eq_top_iff] at hFm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih hlt ((KripkeModel.models_iff M (F m) x).mpr hFm.1)
      · exact (KripkeModel.models_iff M (δ k) x).mpr hFm.2
  -- Step 3: Establish satisfiability of `φ₀ ∧ F_n` (eq. (19)) and `N φ₀ ∧ F_n` (eq. (20)).
  have hsat_pos : ∀ n, ∃ (M : KripkeModel.{u, u, u} L τ₀) (x : M.W),
      L_ext.Models M (L_ext.and φ₀ (L_ext.ofFML (F n))) x := by
    intro n
    by_contra hunsat
    push Not at hunsat
    refine hF_inv n Formula.bot ((oneEquiv_iff L_ext (fmlExtension L) _ Formula.bot).mpr ?_)
    intro M x
    constructor
    · intro h
      exact absurd h (hunsat M x)
    · intro hbot
      rw [fmlExtension_models_iff, KripkeModel.models_iff, Formula.eval_bot] at hbot
      exact absurd hbot bot_ne_top
  have hsat_neg : ∀ n, ∃ (M : KripkeModel.{u, u, u} L τ₀) (x : M.W),
      L_ext.Models M (L_ext.and (L_ext.boolN φ₀) (L_ext.ofFML (F n))) x := by
    intro n
    by_contra hunsat
    push Not at hunsat
    refine hF_inv n (F n) ((oneEquiv_iff L_ext (fmlExtension L) _ (F n)).mpr ?_)
    intro M x
    constructor
    · intro h
      rw [AbstractExtension.models_iff, L_ext.eval_and, inf_eq_top_iff, L_ext.eval_ofFML] at h
      exact (AbstractExtension.models_iff (fmlExtension L) M (F n) x).mpr h.2
    · intro hFn
      have hFn' : (F n).eval M x = ⊤ :=
        (AbstractExtension.models_iff (fmlExtension L) M (F n) x).mp hFn
      have hnotN : ¬ L_ext.Models M (L_ext.boolN φ₀) x := by
        intro hN
        refine hunsat M x ?_
        rw [AbstractExtension.models_iff, L_ext.eval_and, L_ext.eval_ofFML,
          (AbstractExtension.models_iff L_ext M _ x).mp hN, hFn', inf_idem]
      have hφx : L_ext.Models M φ₀ x := by
        by_contra hne
        exact hnotN ((L_ext.models_boolN_iff M φ₀ x).mpr hne)
      rw [AbstractExtension.models_iff, L_ext.eval_and, L_ext.eval_ofFML,
        (AbstractExtension.models_iff L_ext M φ₀ x).mp hφx, hFn', inf_idem]
  -- Step 4: Compactness on `Γ⁺` and `Γ⁻` yields `(M, w)` and `(K, v)` (eq. (21)).
  let decSet : Set (L_ext.Form τ₀) := Set.range fun n ↦ L_ext.ofFML (δ n)
  let Γpos : Set (L_ext.Form τ₀) := insert φ₀ decSet
  let Γneg : Set (L_ext.Form τ₀) := insert (L_ext.boolN φ₀) decSet
  have hfin_bound : ∀ (head : L_ext.Form τ₀) (Δ : Finset (L_ext.Form τ₀)),
      (Δ : Set (L_ext.Form τ₀)) ⊆ insert head decSet →
      ∃ m : ℕ, ∀ γ ∈ Δ, γ = head ∨ ∃ k < m, L_ext.ofFML (δ k) = γ := by
    intro head Δ hΔ
    have hidx : ∀ γ : { g // g ∈ Δ }, ∃ n : ℕ, γ.1 = head ∨ L_ext.ofFML (δ n) = γ.1 := by
      intro γ
      rcases hΔ γ.2 with hEq | ⟨n, hn⟩
      · exact ⟨0, Or.inl hEq⟩
      · exact ⟨n, Or.inr hn⟩
    let idxSet : Finset ℕ := Δ.attach.image fun γ ↦ (hidx γ).choose
    let m : ℕ := idxSet.sup id + 1
    refine ⟨m, ?_⟩
    intro γ hγ
    rcases (hidx ⟨γ, hγ⟩).choose_spec with hEq | hn
    · exact Or.inl hEq
    · right
      have hmem : (hidx ⟨γ, hγ⟩).choose ∈ idxSet :=
        Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
      have hle : (hidx ⟨γ, hγ⟩).choose ≤ idxSet.sup id := Finset.le_sup (f := id) hmem
      exact ⟨(hidx ⟨γ, hγ⟩).choose, Nat.lt_succ_of_le hle, hn⟩
  have hΓpos_fin : ∀ Δ : Finset (L_ext.Form τ₀), (Δ : Set (L_ext.Form τ₀)) ⊆ Γpos →
      ∃ (M : KripkeModel.{u, u, u} L τ₀) (x : M.W),
        L_ext.ModelsSet M (Δ : Set (L_ext.Form τ₀)) x := by
    intro Δ hΔ
    rcases hfin_bound φ₀ Δ hΔ with ⟨m, hm⟩
    rcases hsat_pos m with ⟨M, x, hMx⟩
    rw [AbstractExtension.models_iff, L_ext.eval_and, inf_eq_top_iff, L_ext.eval_ofFML] at hMx
    refine ⟨M, x, (AbstractExtension.modelsSet_iff L_ext M _ x).mpr ?_⟩
    intro γ hγ
    rcases hm γ hγ with hEq | ⟨k, hkm, hEq⟩
    · rw [hEq]
      exact (AbstractExtension.models_iff L_ext M φ₀ x).mpr hMx.1
    · rw [← hEq, AbstractExtension.models_iff, L_ext.eval_ofFML]
      exact (KripkeModel.models_iff M (δ k) x).mp
        (hF_implies_δ M x hkm ((KripkeModel.models_iff M (F m) x).mpr hMx.2))
  have hΓneg_fin : ∀ Δ : Finset (L_ext.Form τ₀), (Δ : Set (L_ext.Form τ₀)) ⊆ Γneg →
      ∃ (M : KripkeModel.{u, u, u} L τ₀) (x : M.W),
        L_ext.ModelsSet M (Δ : Set (L_ext.Form τ₀)) x := by
    intro Δ hΔ
    rcases hfin_bound (L_ext.boolN φ₀) Δ hΔ with ⟨m, hm⟩
    rcases hsat_neg m with ⟨M, x, hMx⟩
    rw [AbstractExtension.models_iff, L_ext.eval_and, inf_eq_top_iff, L_ext.eval_ofFML] at hMx
    refine ⟨M, x, (AbstractExtension.modelsSet_iff L_ext M _ x).mpr ?_⟩
    intro γ hγ
    rcases hm γ hγ with hEq | ⟨k, hkm, hEq⟩
    · rw [hEq]
      exact (AbstractExtension.models_iff L_ext M _ x).mpr hMx.1
    · rw [← hEq, AbstractExtension.models_iff, L_ext.eval_ofFML]
      exact (KripkeModel.models_iff M (δ k) x).mp
        (hF_implies_δ M x hkm ((KripkeModel.models_iff M (F m) x).mpr hMx.2))
  obtain ⟨M, w, hMw⟩ := hComp.satisfiable Γpos hΓpos_fin
  obtain ⟨K, v, hKv⟩ := hComp.satisfiable Γneg hΓneg_fin
  have hMw_φ : L_ext.eval M φ₀ w = ⊤ :=
    (AbstractExtension.models_iff L_ext M φ₀ w).mp
      ((AbstractExtension.modelsSet_iff L_ext M Γpos w).mp hMw φ₀ (Set.mem_insert _ _))
  have hKv_Nφ : L_ext.Models K (L_ext.boolN φ₀) v :=
    (AbstractExtension.modelsSet_iff L_ext K Γneg v).mp hKv (L_ext.boolN φ₀) (Set.mem_insert _ _)
  have hKv_φ : L_ext.eval K φ₀ v ≠ ⊤ := fun heq ↦
    ((L_ext.models_boolN_iff K φ₀ v).mp hKv_Nφ)
      ((AbstractExtension.models_iff L_ext K φ₀ v).mpr heq)
  -- Step 5: `(M, w)` and `(K, v)` have the same `FML_L`-theory and exact values (eqs. (22)-(23)).
  have hTh_eq : (fmlExtension L).theory M w = (fmlExtension L).theory K v := by
    ext (θ : Formula L τ₀)
    obtain ⟨n, rfl⟩ := henum θ
    have hMδ : (δ n).eval M w = ⊤ := by
      have hm := (AbstractExtension.modelsSet_iff L_ext M Γpos w).mp hMw
        (L_ext.ofFML (δ n)) (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
      rw [AbstractExtension.models_iff, L_ext.eval_ofFML] at hm
      exact hm
    have hKδ : (δ n).eval K v = ⊤ := by
      have hk := (AbstractExtension.modelsSet_iff L_ext K Γneg v).mp hKv
        (L_ext.ofFML (δ n)) (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
      rw [AbstractExtension.models_iff, L_ext.eval_ofFML] at hk
      exact hk
    have hmemM : enum n ∈ (fmlExtension L).theory M w ↔ (enum n).eval M w = ⊤ :=
      (AbstractExtension.mem_theory_iff (fmlExtension L) M w (enum n)).trans
        ((fmlExtension_models_iff L M (enum n) w).trans (KripkeModel.models_iff M (enum n) w))
    have hmemK : enum n ∈ (fmlExtension L).theory K v ↔ (enum n).eval K v = ⊤ :=
      (AbstractExtension.mem_theory_iff (fmlExtension L) K v (enum n)).trans
        ((fmlExtension_models_iff L K (enum n) v).trans (KripkeModel.models_iff K (enum n) v))
    have hcore : (enum n).eval M w = ⊤ ↔ (enum n).eval K v = ⊤ := by
      rcases hδ_cases n with hD | hN
      · rw [hD, eval_boolD] at hMδ hKδ
        have h1 : (enum n).eval M w = ⊤ := by
          by_contra hne
          simp only [hne, ↓reduceIte] at hMδ
          exact bot_ne_top hMδ
        have h2 : (enum n).eval K v = ⊤ := by
          by_contra hne
          simp only [hne, ↓reduceIte] at hKδ
          exact bot_ne_top hKδ
        exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      · rw [hN, eval_boolN] at hMδ hKδ
        have h1 : (enum n).eval M w ≠ ⊤ := by
          intro heq
          simp only [heq, ↓reduceIte] at hMδ
          exact bot_ne_top hMδ
        have h2 : (enum n).eval K v ≠ ⊤ := by
          intro heq
          simp only [heq, ↓reduceIte] at hKδ
          exact bot_ne_top hKδ
        exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
    exact hmemM.trans (hcore.trans hmemK.symm)
  have hFML_eq : ∀ ψ' : Formula L τ₀, ψ'.eval M w = ψ'.eval K v :=
    (exact_value_recovery (fmlExtension L) M K w v).mp hTh_eq
  -- Step 6: Unravel and pass to `L_ext`-saturated elementary extensions (eqs. (24)-(27)).
  let U := unravelling M w
  let V := unravelling K v
  let rU : U.W := unravellingRoot M w
  let rV : V.W := unravellingRoot K v
  obtain ⟨Mhat, fU, hfU_elem, hMhat_sat⟩ :=
    saturated_elementary_extension L_ext hComp hTUP hBisim M w
  obtain ⟨Khat, fV, hfV_elem, hKhat_sat⟩ :=
    saturated_elementary_extension L_ext hComp hTUP hBisim K v
  have hMhat_φ : L_ext.eval Mhat φ₀ (fU rU) = ⊤ := by
    have h1 := (exact_value_recovery L_ext U Mhat rU (fU rU)).mp
      ((AbstractExtension.isElementaryEmbedding_iff L_ext fU).mp hfU_elem rU) φ₀
    have h2 := hBisim.eval_eq (unravelling_root_bisimilar M w) φ₀
    rw [← h1, h2, hMw_φ]
  have hKhat_φ : L_ext.eval Khat φ₀ (fV rV) ≠ ⊤ := by
    have h1 := (exact_value_recovery L_ext V Khat rV (fV rV)).mp
      ((AbstractExtension.isElementaryEmbedding_iff L_ext fV).mp hfV_elem rV) φ₀
    have h2 := hBisim.eval_eq (unravelling_root_bisimilar K v) φ₀
    rw [← h1, h2]
    exact hKv_φ
  have hhat_FML : ∀ ψ' : Formula L τ₀, ψ'.eval Mhat (fU rU) = ψ'.eval Khat (fV rV) := by
    intro ψ'
    have h1 := (exact_value_recovery L_ext U Mhat rU (fU rU)).mp
      ((AbstractExtension.isElementaryEmbedding_iff L_ext fU).mp hfU_elem rU) (L_ext.ofFML ψ')
    have h2 := (exact_value_recovery L_ext V Khat rV (fV rV)).mp
      ((AbstractExtension.isElementaryEmbedding_iff L_ext fV).mp hfV_elem rV) (L_ext.ofFML ψ')
    rw [L_ext.eval_ofFML, L_ext.eval_ofFML] at h1 h2
    have h3 := fml_bisimulation_invariant (unravelling_root_bisimilar M w) ψ'
    have h4 := fml_bisimulation_invariant (unravelling_root_bisimilar K v) ψ'
    rw [← h1, h3, hFML_eq ψ', ← h4, h2]
  -- Step 7: Hennessy–Milner gives bisimilarity, contradicting strong bisimulation invariance.
  have hbis : Bisimilar Mhat (fU rU) Khat (fV rV) :=
    hennessy_milner_property Mhat Khat hMhat_sat.toFML hKhat_sat.toFML (fU rU) (fV rV) hhat_FML
  have hcontra := hBisim.eval_eq hbis φ₀
  rw [hMhat_φ] at hcontra
  exact hKhat_φ hcontra.symm

/-- **Theorem 1 (`thm:lindstrom`, `main.tex:1262-1470`)**: Lindström maximality for Fitting's
modal logic over a fixed finite Heyting algebra `L`. Every abstract extension `L_ext` of `FML_L`
that is compact, has the Tarski Union Property, and is strongly invariant under bisimulation is
`1`-expressively equivalent to `FML_L`. -/
theorem lindstrom_maximality
    (L_ext : AbstractExtension.{u} L)
    (hComp : L_ext.IsCompact) (hTUP : L_ext.HasTarskiUnionProperty)
    (hBisim : L_ext.IsStronglyBisimInvariant) :
    OneExpressiveEquiv L_ext (fmlExtension L) := by
  rw [oneExpressiveEquiv_iff]
  refine ⟨?_, ?_⟩
  · -- `L_ext ≤₁ FML_L`
    rw [oneExpressiveLe_iff]
    intro τ φ
    by_cases hL : Nontrivial L
    · obtain ⟨s, φ₀, hφ₀⟩ := L_ext.finite_occurrence φ
      let ι : { p : τ // p ∈ s } ↪ τ := Function.Embedding.subtype (· ∈ s)
      obtain ⟨ψ₀, hψ₀⟩ := lindstrom_finite_sig L_ext hComp hTUP hBisim φ₀
      refine ⟨ψ₀.map ι, (oneEquiv_iff L_ext (fmlExtension L) φ (ψ₀.map ι)).mpr ?_⟩
      intro M x
      let x₀ : (M.reduct ι).W := x
      have hx := (oneEquiv_iff L_ext (fmlExtension L) φ₀ ψ₀).mp hψ₀ (M.reduct ι) x₀
      calc
        L_ext.Models M φ x
          ↔ L_ext.eval M φ x = ⊤ := AbstractExtension.models_iff L_ext M φ x
        _ ↔ L_ext.eval (M.reduct ι) φ₀ x₀ = ⊤ := by rw [← hφ₀, L_ext.eval_map ι M φ₀ x]
        _ ↔ L_ext.Models (M.reduct ι) φ₀ x₀ := (AbstractExtension.models_iff L_ext _ φ₀ x₀).symm
        _ ↔ (fmlExtension L).Models (M.reduct ι) ψ₀ x₀ := hx
        _ ↔ ψ₀.eval (M.reduct ι) x₀ = ⊤ :=
            (fmlExtension_models_iff L _ ψ₀ x₀).trans (KripkeModel.models_iff _ ψ₀ x₀)
        _ ↔ (ψ₀.map ι).eval M x = ⊤ := by rw [Formula.eval_map ι M ψ₀ x]
        _ ↔ (fmlExtension L).Models M (ψ₀.map ι) x :=
            (KripkeModel.models_iff M _ x).symm.trans (fmlExtension_models_iff L M _ x).symm
    · have _ : Subsingleton L := not_nontrivial_iff_subsingleton.mp hL
      refine ⟨Formula.top, (oneEquiv_iff L_ext (fmlExtension L) φ Formula.top).mpr ?_⟩
      intro M x
      rw [AbstractExtension.models_iff, fmlExtension_models_iff, KripkeModel.models_iff,
        Formula.eval_top]
      exact ⟨fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
  · -- `FML_L ≤₁ L_ext`
    rw [oneExpressiveLe_iff]
    intro τ (ψ : Formula L τ)
    refine ⟨L_ext.ofFML ψ, (oneEquiv_iff (fmlExtension L) L_ext ψ (L_ext.ofFML ψ)).mpr ?_⟩
    intro M x
    rw [fmlExtension_models_iff, KripkeModel.models_iff, AbstractExtension.models_iff,
      L_ext.eval_ofFML]

/-! ### Corollary 1: Exact-value definability (`cor:value-fibres`, `main.tex:1473-1500`) -/

/-- **Corollary 1 (`cor:value-fibres`, `main.tex:1473-1500`)**: Exact-value definability. Under
the assumptions of Theorem 1, for every `φ ∈ L_ext(τ)` and every `ℓ ∈ L`, there exists an
`FML_L(τ)`-formula `θ` defining the exact-value fibre `{(M, x) | ⟦φ⟧_M(x) = ℓ}`. -/
theorem exact_value_definability
    (L_ext : AbstractExtension.{u} L)
    (hComp : L_ext.IsCompact) (hTUP : L_ext.HasTarskiUnionProperty)
    (hBisim : L_ext.IsStronglyBisimInvariant)
    {τ : Type u} (φ : L_ext.Form τ) (ℓ : L) :
    ∃ θ : Formula L τ, ∀ (M : KripkeModel.{u, u, u} L τ) (x : M.W),
      M.Models θ x ↔ L_ext.eval M φ x = ℓ := by
  by_cases hL : Nontrivial L
  · have hle := ((oneExpressiveEquiv_iff L_ext (fmlExtension L)).mp
      (lindstrom_maximality L_ext hComp hTUP hBisim)).1
    obtain ⟨θ, hθ⟩ := (oneExpressiveLe_iff L_ext (fmlExtension L)).mp hle (L_ext.test ℓ φ)
    refine ⟨θ, ?_⟩
    intro M x
    have hx := (oneEquiv_iff L_ext (fmlExtension L) (L_ext.test ℓ φ) θ).mp hθ M x
    rw [← fmlExtension_models_iff L M θ x, ← hx, AbstractExtension.models_iff,
      L_ext.eval_test, exactTest_eq_top_iff]
  · have _ : Subsingleton L := not_nontrivial_iff_subsingleton.mp hL
    refine ⟨Formula.top, fun M x ↦ ?_⟩
    simp only [KripkeModel.models_iff, Formula.eval_top, true_iff]
    exact Subsingleton.elim _ _

end LindstromMaximality

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

section NonVacuityWitnesses

/-- The 3-element chain `{0 < 1 < 2}`, used with `Bool` to form a concrete 6-element non-linear,
non-Boolean finite Heyting algebra `ThreeChain × Bool`. -/
@[ext]
structure ThreeChain : Type where
  /-- Underlying index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace ThreeChain

private def toFin3Equiv : ThreeChain ≃ Fin 3 where
  toFun := ThreeChain.val
  invFun := ThreeChain.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite : Finite ThreeChain :=
  Finite.of_equiv (Fin 3) toFin3Equiv.symm

instance instLinearOrder : LinearOrder ThreeChain :=
  LinearOrder.lift' ThreeChain.val (fun _ _ h ↦ ThreeChain.ext h)

instance instBoundedOrder : BoundedOrder ThreeChain where
  top := ⟨2⟩
  bot := ⟨0⟩
  le_top a := Nat.le_of_lt_succ a.val.isLt
  bot_le a := Nat.zero_le a.val.val

instance instHeytingAlgebra : HeytingAlgebra ThreeChain :=
  (LinearOrder.toBiheytingAlgebra (α := ThreeChain)).toHeytingAlgebra

instance instNontrivial : Nontrivial ThreeChain :=
  ⟨⟨⟨0⟩, ⟨2⟩, by decide⟩⟩

theorem le_iff (a b : ThreeChain) : a ≤ b ↔ a.val.val ≤ b.val.val :=
  Iff.rfl

end ThreeChain

/-- The 6-element non-linear, non-Boolean finite Heyting algebra `ThreeChain × Bool` witnesses
that the hypotheses of `lindstrom_maximality` and `exact_value_definability` are jointly
inhabited on genuine non-linear, non-Boolean finite Heyting algebras without vacuity. -/
theorem nonLinearNonBoolean_joint_witness :
    (∃ a b : ThreeChain × Bool, ¬ (a ≤ b) ∧ ¬ (b ≤ a)) ∧
    (∃ a : ThreeChain × Bool, a ⊔ aᶜ ≠ ⊤) ∧
    (fmlExtension (ThreeChain × Bool)).IsCompact ∧
    (fmlExtension (ThreeChain × Bool)).HasTarskiUnionProperty ∧
    (fmlExtension (ThreeChain × Bool)).IsStronglyBisimInvariant ∧
    OneExpressiveEquiv (fmlExtension (ThreeChain × Bool)) (fmlExtension (ThreeChain × Bool)) := by
  refine ⟨?_, ?_,
    fmlExtension_isCompact (ThreeChain × Bool),
    fmlExtension_hasTarskiUnionProperty (ThreeChain × Bool),
    fmlExtension_isStronglyBisimInvariant (ThreeChain × Bool),
    lindstrom_maximality (fmlExtension (ThreeChain × Bool))
      (fmlExtension_isCompact (ThreeChain × Bool))
      (fmlExtension_hasTarskiUnionProperty (ThreeChain × Bool))
      (fmlExtension_isStronglyBisimInvariant (ThreeChain × Bool))⟩
  · -- Non-linearity: `(⟨2⟩, false)` and `(⟨0⟩, true)` are incomparable.
    refine ⟨(⟨2⟩, false), (⟨0⟩, true), ?_, ?_⟩
    · intro h
      have h1 : (2 : ℕ) ≤ 0 := (ThreeChain.le_iff ⟨2⟩ ⟨0⟩).mp h.1
      omega
    · intro h
      have h2 : true ≤ false := h.2
      exact absurd h2 (by decide)
  · -- Non-Boolean: `(⟨1⟩, true)` satisfies `a ⊔ aᶜ ≠ ⊤` because `⟨1⟩ᶜ = ⟨0⟩` in `ThreeChain`.
    refine ⟨(⟨1⟩, true), ?_⟩
    intro h
    have h1 : (⟨1⟩ : ThreeChain) ⊔ (⟨1⟩ : ThreeChain)ᶜ = ⊤ := congrArg Prod.fst h
    have hcompl : (⟨1⟩ : ThreeChain)ᶜ = (⟨0⟩ : ThreeChain) := by
      apply le_antisymm
      · have hle : (⟨1⟩ : ThreeChain)ᶜ ≤ (⟨1⟩ : ThreeChain) ⇨ (⊥ : ThreeChain) :=
          le_of_eq (himp_bot (⟨1⟩ : ThreeChain)).symm
        have hinf : (⟨1⟩ : ThreeChain)ᶜ ⊓ (⟨1⟩ : ThreeChain) ≤ (⊥ : ThreeChain) :=
          le_himp_iff.mp hle
        by_contra hgt
        have h1val : (⟨1⟩ : ThreeChain).val.val = 1 := rfl
        have hne : (⟨1⟩ : ThreeChain)ᶜ.val.val ≠ 0 := fun hz ↦
          hgt ((ThreeChain.le_iff _ _).mpr (by omega))
        have hge : (⟨1⟩ : ThreeChain) ≤ (⟨1⟩ : ThreeChain)ᶜ :=
          (ThreeChain.le_iff _ _).mpr (by omega)
        have hmin : (⟨1⟩ : ThreeChain)ᶜ ⊓ (⟨1⟩ : ThreeChain) = (⟨1⟩ : ThreeChain) :=
          inf_eq_right.mpr hge
        rw [hmin] at hinf
        have hbad : (1 : ℕ) ≤ 0 := (ThreeChain.le_iff ⟨1⟩ ⟨0⟩).mp hinf
        omega
      · exact bot_le
    rw [hcompl] at h1
    have hsup : (⟨1⟩ : ThreeChain) ⊔ (⟨0⟩ : ThreeChain) = (⟨1⟩ : ThreeChain) :=
      sup_eq_left.mpr bot_le
    rw [hsup] at h1
    have hbad : (1 : ℕ) = 2 := congrArg (fun x : ThreeChain ↦ x.val.val) h1
    omega

/-- Concrete 3-state non-degenerate Kripke model over `ThreeChain × Bool` witnessing
`models_diamond1_iff`, `realization_extension`, and `saturated_elementary_extension`. -/
theorem concrete_kripke_model_witness :
    ∃ (M : KripkeModel.{0, 0, 0} (ThreeChain × Bool) Unit) (x : M.W),
      M.Models (Formula.diamond1 (Formula.var ())) x ∧
      ∃ (K : KripkeModel.{0, 0, 0} (ThreeChain × Bool) Unit)
        (f : KripkeEmbedding (unravelling M x) K),
        (fmlExtension (ThreeChain × Bool)).IsElementaryEmbedding f ∧
        (fmlExtension (ThreeChain × Bool)).IsSaturated K := by
  let M : KripkeModel.{0, 0, 0} (ThreeChain × Bool) Unit :=
    { W := Fin 3
      nonempty := ⟨0⟩
      R := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
      V := fun _ a ↦
        if a = 0 then (⟨0⟩, false)
        else if a = 1 then (⟨2⟩, true)
        else (⟨1⟩, false) }
  refine ⟨M, (0 : Fin 3), ?_,
    saturated_elementary_extension (fmlExtension (ThreeChain × Bool))
      (fmlExtension_isCompact (ThreeChain × Bool))
      (fmlExtension_hasTarskiUnionProperty (ThreeChain × Bool))
      (fmlExtension_isStronglyBisimInvariant (ThreeChain × Bool)) M (0 : Fin 3)⟩
  rw [models_diamond1_iff]
  refine ⟨(1 : Fin 3), Or.inl ⟨rfl, rfl⟩, ?_⟩
  rw [KripkeModel.models_iff, Formula.eval_var]
  rfl

end NonVacuityWitnesses

end Papers.arxiv_2608_08755
