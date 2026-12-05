module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18248.OmegaExact
import Mathlib.Tactic.Linarith

/-!
# Inductive Exactness Steps for `ω*`-Powers and First-Order Shuffle Extensions

This module proves the dual rank-induction step `omegaStarStep_exact` for `omegaStarType` and
the first-order extension step `shuffleStep_fo_exact` for `shuffleType`.

## Main results

- `Papers.arxiv_2605_18248.omegaStarStep_exact`: inductive rank step for `omegaStarType`.
- `Papers.arxiv_2605_18248.isDenselyColored_rat_lt`, `isDenselyColored_rat_gt`: open rays of `ℚ`
  are densely colored without endpoints.
- `Papers.arxiv_2605_18248.shuffleStep_fo_exact`: inductive FO rank step for `shuffleType`.

## References

- H. Läuchli and J. Leonard, *On the elementary theory of linear order*, Fundamenta Mathematicae
  59 (1966), 109–116.
- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102(3) (1975), 379–419.
- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### `omegaStarPow` Inductive Step -/

/-- Split `ℕᵒᵈ` at `toDual i₀` into `ℕᵒᵈ + Unit + Fin i₀`. -/
private noncomputable def omegaStarSplitAtEquiv {k : ℕ} (M : Chain.{0} k) (i₀ : ℕ) :
    ChainEquiv ((M.omegaStarPow.sum M).sum (M.finPow i₀)) M.omegaStarPow := by
  let A := (M.omegaStarPow.sum M).sum (M.finPow i₀)
  let g : A.carrier → M.omegaStarPow.carrier := fun x =>
    match ofLex x with
    | Sum.inl q =>
        match ofLex q with
        | Sum.inl p =>
            toLex ⟨OrderDual.toDual (i₀ + 1 + OrderDual.ofDual (ofLex p).1), (ofLex p).2⟩
        | Sum.inr a => toLex ⟨OrderDual.toDual i₀, a⟩
    | Sum.inr p => toLex ⟨OrderDual.toDual (i₀ - 1 - (ofLex p).1.1), (ofLex p).2⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨q | p, rfl⟩ := toLex.surjective x <;> obtain ⟨q' | p', rfl⟩ := toLex.surjective y
    · have hq : q < q' := Sum.Lex.inl_lt_inl_iff.mp hxy
      obtain ⟨p₁ | a₁, rfl⟩ := toLex.surjective q <;>
        obtain ⟨p₂ | a₂, rfl⟩ := toLex.surjective q'
      · have hp := sigmaLex_const_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hq)
        apply sigmaLex_const_lt_iff.mpr
        dsimp only [g, ofLex_toLex]
        rcases hp with hlt | ⟨heq, hlt⟩
        · have hlt' : OrderDual.ofDual (ofLex p₂).1 < OrderDual.ofDual (ofLex p₁).1 := hlt
          exact Or.inl (show i₀ + 1 + OrderDual.ofDual (ofLex p₂).1 <
            i₀ + 1 + OrderDual.ofDual (ofLex p₁).1 by omega)
        · exact Or.inr ⟨congrArg (fun d => OrderDual.toDual (i₀ + 1 + OrderDual.ofDual d)) heq, hlt⟩
      · apply sigmaLex_const_lt_iff.mpr
        left
        dsimp only [g, ofLex_toLex]
        exact show i₀ < i₀ + 1 + OrderDual.ofDual (ofLex p₁).1 by omega
      · exact absurd hq (not_lt_of_ge (Sum.Lex.inl_le_inr p₂ a₁))
      · exact sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, Sum.Lex.inr_lt_inr_iff.mp hq⟩)
    · obtain ⟨p₁ | a₁, rfl⟩ := toLex.surjective q
      · apply sigmaLex_const_lt_iff.mpr
        left
        dsimp only [g, ofLex_toLex]
        exact show i₀ - 1 - (ofLex p').1.1 < i₀ + 1 + OrderDual.ofDual (ofLex p₁).1 by omega
      · apply sigmaLex_const_lt_iff.mpr
        left
        dsimp only [g, ofLex_toLex]
        have := (ofLex p').1.2
        exact show i₀ - 1 - (ofLex p').1.1 < i₀ by omega
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr q' p))
    · have hp := sigmaLex_const_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
      apply sigmaLex_const_lt_iff.mpr
      dsimp only [g, ofLex_toLex]
      rcases hp with hlt | ⟨heq, hlt⟩
      · have hlt' : (ofLex p).1.1 < (ofLex p').1.1 := hlt
        have hlt2 : (ofLex p').1.1 < i₀ := (ofLex p').1.2
        exact Or.inl (show i₀ - 1 - (ofLex p').1.1 < i₀ - 1 - (ofLex p).1.1 by omega)
      · exact Or.inr ⟨congrArg (fun j : Fin i₀ => OrderDual.toDual (i₀ - 1 - j.1)) heq, hlt⟩
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨d, a⟩, rfl⟩ := toLex.surjective y
    let m := OrderDual.ofDual d
    by_cases hlt : m < i₀
    · refine ⟨Sum.inrₗ (toLex ⟨⟨i₀ - 1 - m, by omega⟩, a⟩), ?_⟩
      apply toLex.injective
      refine Sigma.ext ?_ (heq_of_eq rfl)
      change OrderDual.toDual (i₀ - 1 - (i₀ - 1 - m)) = d
      have : i₀ - 1 - (i₀ - 1 - m) = m := by omega
      rw [this]; rfl
    · by_cases heq : m = i₀
      · refine ⟨Sum.inlₗ (Sum.inrₗ a), ?_⟩
        apply toLex.injective
        exact Sigma.ext
          (by change OrderDual.toDual i₀ = d; exact congrArg OrderDual.toDual heq.symm)
          (heq_of_eq rfl)
      · refine ⟨Sum.inlₗ (Sum.inlₗ (toLex ⟨OrderDual.toDual (m - i₀ - 1), a⟩)), ?_⟩
        apply toLex.injective
        refine Sigma.ext ?_ (heq_of_eq rfl)
        change OrderDual.toDual (i₀ + 1 + (m - i₀ - 1)) = d
        have : i₀ + 1 + (m - i₀ - 1) = m := by omega
        rw [this]; rfl
  have hPred : ∀ p x, M.omegaStarPow.pred p (g x) ↔ A.pred p x := by
    intro p x
    obtain ⟨q | q, rfl⟩ := toLex.surjective x
    · obtain ⟨q' | a, rfl⟩ := toLex.surjective q <;> rfl
    · rfl
  exact chainEquivOfStrictMonoSurj g hMono hSurj hPred

private theorem omegaStarPow_fo_at {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier)
    (i₀ : ℕ) (c : M.carrier) :
    chainType r M.omegaStarPow
        (Fin.snoc Fin.elim0 (toLex (⟨OrderDual.toDual i₀, c⟩ : Σ _ : ℕᵒᵈ, M.carrier)))
        (liftSetsOmegaStar M V) =
      addType (chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V))
        (addType (chainType r M (Fin.snoc Fin.elim0 c) V)
          (finPowType (chainType r M Fin.elim0 V) i₀)) := by
  let e := omegaStarSplitAtEquiv M i₀
  have hFin : finPowType (chainType r M Fin.elim0 V) i₀ =
      chainType r (M.finPow i₀) Fin.elim0 (liftSetsFinPow M V i₀) :=
    (chainType_finPow M V i₀).symm
  have hAssoc : addType (chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V))
      (addType (chainType r M (Fin.snoc Fin.elim0 c) V)
        (finPowType (chainType r M Fin.elim0 V) i₀)) =
      addType
        (addType (chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V))
          (chainType r M (Fin.snoc Fin.elim0 c) V))
        (finPowType (chainType r M Fin.elim0 V) i₀) := by
    rw [hFin,
        ← chainType_sum r M (M.finPow i₀) (Fin.snoc Fin.elim0 c) Fin.elim0 V
          (liftSetsFinPow M V i₀),
        ← chainType_sum r M.omegaStarPow (M.sum (M.finPow i₀)) Fin.elim0 _
          (liftSetsOmegaStar M V) _,
        ← chainType_sum r M.omegaStarPow M Fin.elim0 (Fin.snoc Fin.elim0 c)
          (liftSetsOmegaStar M V) V,
        ← chainType_sum r (M.omegaStarPow.sum M) (M.finPow i₀) _ Fin.elim0 _
          (liftSetsFinPow M V i₀)]
    let eA : ChainEquiv ((M.omegaStarPow.sum M).sum (M.finPow i₀))
        (M.omegaStarPow.sum (M.sum (M.finPow i₀))) :=
      chainEquivOfStrictMonoSurj
        (fun x => match ofLex x with
          | Sum.inl ab => match ofLex ab with
            | Sum.inl a => Sum.inlₗ a
            | Sum.inr b => Sum.inrₗ (Sum.inlₗ b)
          | Sum.inr c' => Sum.inrₗ (Sum.inrₗ c'))
        (by
          intro x y hxy
          obtain ⟨ab | c₁, rfl⟩ := toLex.surjective x <;>
            obtain ⟨ab' | c₂, rfl⟩ := toLex.surjective y
          · have h1 : ab < ab' := Sum.Lex.inl_lt_inl_iff.mp hxy
            obtain ⟨a₁ | b₁, rfl⟩ := toLex.surjective ab <;>
              obtain ⟨a₂ | b₂, rfl⟩ := toLex.surjective ab'
            · exact Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mp h1)
            · exact Sum.Lex.inl_lt_inr _ _
            · exact absurd h1 (not_lt_of_ge (Sum.Lex.inl_le_inr a₂ b₁))
            · exact Sum.Lex.inr_lt_inr_iff.mpr
                (Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inr_lt_inr_iff.mp h1))
          · obtain ⟨a₁ | b₁, rfl⟩ := toLex.surjective ab
            · exact Sum.Lex.inl_lt_inr _ _
            · exact Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)
          · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr ab' c₁))
          · exact Sum.Lex.inr_lt_inr_iff.mpr
              (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mp hxy)))
        (by
          intro y
          obtain ⟨a | bc, rfl⟩ := toLex.surjective y
          · exact ⟨Sum.inlₗ (Sum.inlₗ a), rfl⟩
          · obtain ⟨b | c', rfl⟩ := toLex.surjective bc
            · exact ⟨Sum.inlₗ (Sum.inrₗ b), rfl⟩
            · exact ⟨Sum.inrₗ c', rfl⟩)
        (by
          intro p x
          obtain ⟨ab | c', rfl⟩ := toLex.surjective x
          · obtain ⟨a | b, rfl⟩ := toLex.surjective ab <;> rfl
          · rfl)
    rw [← chainType_congr eA r]
    congr 1
    · funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      have h0 : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
      have hsnoc : Fin.snoc (α := fun _ => M.carrier) Fin.elim0 c (0 : Fin 1) = c := by
        rw [h0]; exact Fin.snoc_last (α := fun _ => M.carrier) c Fin.elim0
      have hL : Fin.append (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → M.omegaStarPow.carrier))
          (Sum.inrₗ ∘ Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c)
            (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → (M.finPow i₀).carrier)))
          (0 : Fin (0 + (1 + 0))) = Sum.inrₗ (Sum.inlₗ c) := by
        have hz : (0 : Fin (0 + (1 + 0))) = Fin.natAdd 0 (Fin.castAdd 0 (0 : Fin 1)) := by
          ext; simp
        rw [hz, Fin.append_right, Function.comp_apply, Fin.append_left, Function.comp_apply, hsnoc]
      have hR : Fin.append (Sum.inlₗ ∘ Fin.append
            (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → M.omegaStarPow.carrier))
            (Sum.inrₗ ∘ Fin.snoc Fin.elim0 c))
          (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → (M.finPow i₀).carrier))
          (0 : Fin ((0 + 1) + 0)) = Sum.inlₗ (Sum.inrₗ c) := by
        have hz : (0 : Fin ((0 + 1) + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := by
          ext; simp
        rw [hz, Fin.append_left, Function.comp_apply, Fin.append_right, Function.comp_apply, hsnoc]
      exact hL.trans (congrArg eA.toOrderIso hR).symm
    · funext j
      ext y
      obtain ⟨a | bc, rfl⟩ := toLex.surjective y
      · constructor
        · rintro (⟨a', ha', hEq⟩ | ⟨_, _, hEq⟩)
          · have := Sum.inl.inj (toLex.injective hEq); subst this
            exact ⟨Sum.inlₗ (Sum.inlₗ a'), Or.inl ⟨Sum.inlₗ a', Or.inl ⟨a', ha', rfl⟩, rfl⟩, rfl⟩
          · cases toLex.injective hEq
        · rintro ⟨w, hw, hwEq⟩
          obtain ⟨ab | c', rfl⟩ := toLex.surjective w
          · obtain ⟨a' | b', rfl⟩ := toLex.surjective ab
            · have := Sum.inl.inj (toLex.injective hwEq); subst this
              rcases hw with ⟨ab', hab', hEq⟩ | ⟨_, _, hEq⟩
              · have := Sum.inl.inj (toLex.injective hEq); subst this
                rcases hab' with ⟨a'', ha'', hEq2⟩ | ⟨_, _, hEq2⟩
                · have := Sum.inl.inj (toLex.injective hEq2); subst this
                  exact Or.inl ⟨a'', ha'', rfl⟩
                · cases toLex.injective hEq2
              · cases toLex.injective hEq
            · cases toLex.injective hwEq
          · cases toLex.injective hwEq
      · obtain ⟨b | c', rfl⟩ := toLex.surjective bc
        · constructor
          · rintro (⟨_, _, hEq⟩ | ⟨bc', hbc', hEq⟩)
            · cases toLex.injective hEq
            · have := Sum.inr.inj (toLex.injective hEq); subst this
              rcases hbc' with ⟨b', hb', hEq2⟩ | ⟨_, _, hEq2⟩
              · have := Sum.inl.inj (toLex.injective hEq2); subst this
                exact ⟨Sum.inlₗ (Sum.inrₗ b'),
                  Or.inl ⟨Sum.inrₗ b', Or.inr ⟨b', hb', rfl⟩, rfl⟩, rfl⟩
              · cases toLex.injective hEq2
          · rintro ⟨w, hw, hwEq⟩
            obtain ⟨ab | c'', rfl⟩ := toLex.surjective w
            · obtain ⟨a' | b', rfl⟩ := toLex.surjective ab
              · cases toLex.injective hwEq
              · have := Sum.inl.inj (toLex.injective (Sum.inr.inj (toLex.injective hwEq)))
                subst this
                rcases hw with ⟨ab', hab', hEq⟩ | ⟨_, _, hEq⟩
                · have := Sum.inl.inj (toLex.injective hEq); subst this
                  rcases hab' with ⟨_, _, hEq2⟩ | ⟨b'', hb'', hEq2⟩
                  · cases toLex.injective hEq2
                  · have := Sum.inr.inj (toLex.injective hEq2); subst this
                    exact Or.inr ⟨Sum.inlₗ b'', Or.inl ⟨b'', hb'', rfl⟩, rfl⟩
                · cases toLex.injective hEq
            · cases toLex.injective (Sum.inr.inj (toLex.injective hwEq))
        · constructor
          · rintro (⟨_, _, hEq⟩ | ⟨bc', hbc', hEq⟩)
            · cases toLex.injective hEq
            · have := Sum.inr.inj (toLex.injective hEq); subst this
              rcases hbc' with ⟨_, _, hEq2⟩ | ⟨c'', hc'', hEq2⟩
              · cases toLex.injective hEq2
              · have := Sum.inr.inj (toLex.injective hEq2); subst this
                exact ⟨Sum.inrₗ c'', Or.inr ⟨c'', hc'', rfl⟩, rfl⟩
          · rintro ⟨w, hw, hwEq⟩
            obtain ⟨ab | c'', rfl⟩ := toLex.surjective w
            · obtain ⟨a' | b', rfl⟩ := toLex.surjective ab
              · cases toLex.injective hwEq
              · cases toLex.injective (Sum.inr.inj (toLex.injective hwEq))
            · have := Sum.inr.inj (toLex.injective (Sum.inr.inj (toLex.injective hwEq)))
              subst this
              rcases hw with ⟨_, _, hEq⟩ | ⟨c''', hc''', hEq⟩
              · cases toLex.injective hEq
              · have := Sum.inr.inj (toLex.injective hEq); subst this
                exact Or.inr ⟨Sum.inrₗ c''', Or.inr ⟨c''', hc''', rfl⟩, rfl⟩
  rw [hAssoc, hFin,
      ← chainType_sum r M.omegaStarPow M Fin.elim0 (Fin.snoc Fin.elim0 c)
        (liftSetsOmegaStar M V) V,
      ← chainType_sum r (M.omegaStarPow.sum M) (M.finPow i₀)
        (Fin.append (Sum.inlₗ ∘ Fin.elim0) (Sum.inrₗ ∘ Fin.snoc Fin.elim0 c)) Fin.elim0 _
        (liftSetsFinPow M V i₀),
      ← chainType_congr e r]
  congr 1
  · funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    have h0 : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
    have hsnoc : Fin.snoc (α := fun _ => M.carrier) Fin.elim0 c (0 : Fin 1) = c := by
      rw [h0]; exact Fin.snoc_last (α := fun _ => M.carrier) c Fin.elim0
    have hR : Fin.append (Sum.inlₗ ∘ Fin.append
          (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → M.omegaStarPow.carrier))
          (Sum.inrₗ ∘ Fin.snoc Fin.elim0 c))
        (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → (M.finPow i₀).carrier))
        (0 : Fin ((0 + 1) + 0)) = Sum.inlₗ (Sum.inrₗ c) := by
      have hz : (0 : Fin ((0 + 1) + 0)) = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := by
        ext; simp
      rw [hz, Fin.append_left, Function.comp_apply, Fin.append_right, Function.comp_apply, hsnoc]
    have hLhs : Fin.snoc (α := fun _ => M.omegaStarPow.carrier) Fin.elim0
        (toLex (⟨OrderDual.toDual i₀, c⟩ : Σ _ : ℕᵒᵈ, M.carrier)) (0 : Fin 1) =
        toLex (⟨OrderDual.toDual i₀, c⟩ : Σ _ : ℕᵒᵈ, M.carrier) := by
      rw [h0]
      exact Fin.snoc_last (α := fun _ => M.omegaStarPow.carrier)
        (toLex (⟨OrderDual.toDual i₀, c⟩ : Σ _ : ℕᵒᵈ, M.carrier)) Fin.elim0
    have hRhs : e.toOrderIso (Fin.append (Sum.inlₗ ∘ Fin.append
          (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → M.omegaStarPow.carrier))
          (Sum.inrₗ ∘ Fin.snoc Fin.elim0 c))
        (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → (M.finPow i₀).carrier))
        (0 : Fin ((0 + 1) + 0))) = toLex (⟨OrderDual.toDual i₀, c⟩ : Σ _ : ℕᵒᵈ, M.carrier) :=
      (congrArg e.toOrderIso hR).trans rfl
    exact hLhs.trans hRhs.symm
  · funext j
    ext z
    obtain ⟨⟨d, a⟩, rfl⟩ := toLex.surjective z
    let m := OrderDual.ofDual d
    constructor
    · intro ha
      by_cases hlt : m < i₀
      · refine ⟨Sum.inrₗ (toLex ⟨⟨i₀ - 1 - m, by omega⟩, a⟩),
          Or.inr ⟨toLex ⟨⟨i₀ - 1 - m, by omega⟩, a⟩, ha, rfl⟩, ?_⟩
        apply toLex.injective
        refine Sigma.ext ?_ (heq_of_eq rfl)
        change OrderDual.toDual (i₀ - 1 - (i₀ - 1 - m)) = d
        have : i₀ - 1 - (i₀ - 1 - m) = m := by omega
        rw [this]; rfl
      · by_cases heq : m = i₀
        · refine ⟨Sum.inlₗ (Sum.inrₗ a), Or.inl ⟨Sum.inrₗ a, Or.inr ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
          apply toLex.injective
          exact Sigma.ext (by
            change OrderDual.toDual i₀ = d
            exact congrArg OrderDual.toDual heq.symm) (heq_of_eq rfl)
        · refine ⟨Sum.inlₗ (Sum.inlₗ (toLex ⟨OrderDual.toDual (m - i₀ - 1), a⟩)),
            Or.inl ⟨Sum.inlₗ (toLex ⟨OrderDual.toDual (m - i₀ - 1), a⟩),
              Or.inl ⟨toLex ⟨OrderDual.toDual (m - i₀ - 1), a⟩, ha, rfl⟩, rfl⟩,
            ?_⟩
          apply toLex.injective
          refine Sigma.ext ?_ (heq_of_eq rfl)
          change OrderDual.toDual (i₀ + 1 + (m - i₀ - 1)) = d
          have : i₀ + 1 + (m - i₀ - 1) = m := by omega
          rw [this]; rfl
    · rintro ⟨w, hw, hwEq⟩
      obtain ⟨q | p, rfl⟩ := toLex.surjective w
      · rcases hw with ⟨q', hq', hEq⟩ | ⟨_, _, hEq⟩
        · have := Sum.inl.inj (toLex.injective hEq); subst this
          rcases hq' with ⟨p', hp', rfl⟩ | ⟨a', ha', rfl⟩
          · have hA : (ofLex p').2 = a := congrArg (fun u => (ofLex u).2) hwEq
            change a ∈ V j
            rwa [← hA]
          · have hA : a' = a := congrArg (fun u => (ofLex u).2) hwEq
            change a ∈ V j
            rwa [← hA]
        · cases toLex.injective hEq
      · rcases hw with ⟨_, _, hEq⟩ | ⟨p', hp', hEq⟩
        · cases toLex.injective hEq
        · have := Sum.inr.inj (toLex.injective hEq); subst this
          have hA : (ofLex p').2 = a := congrArg (fun u => (ofLex u).2) hwEq
          change a ∈ V j
          rwa [← hA]

/-- Split `ℕᵒᵈ` by a strictly increasing `f : ℕ → ℕ` into
`(Σₗ d : ℕᵒᵈ, Fin (f (ofDual d + 1) - f (ofDual d))) ⊕ₗ Fin (f 0)`. -/
private noncomputable def natDualSplitBySeq (f : ℕ → ℕ) (hf : StrictMono f) :
    ((Σₗ d : ℕᵒᵈ, Fin (f (OrderDual.ofDual d + 1) - f (OrderDual.ofDual d))) ⊕ₗ Fin (f 0)) ≃o
      ℕᵒᵈ := by
  let g : ((Σₗ d : ℕᵒᵈ, Fin (f (OrderDual.ofDual d + 1) - f (OrderDual.ofDual d))) ⊕ₗ
      Fin (f 0)) → ℕᵒᵈ := fun x =>
    match ofLex x with
    | Sum.inl p =>
        OrderDual.toDual (f (OrderDual.ofDual (ofLex p).1 + 1) - 1 - (ofLex p).2.1)
    | Sum.inr i => OrderDual.toDual (f 0 - 1 - i.1)
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨p | i, rfl⟩ := toLex.surjective x <;> obtain ⟨q | j, rfl⟩ := toLex.surjective y
    · have hpq := sigmaLex_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
      obtain ⟨⟨d₁, k₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨d₂, k₂⟩, rfl⟩ := toLex.surjective q
      change f (OrderDual.ofDual d₂ + 1) - 1 - k₂.1 < f (OrderDual.ofDual d₁ + 1) - 1 - k₁.1
      rcases hpq with hlt | ⟨heq, hlt⟩
      · have hlt' : OrderDual.ofDual d₂ < OrderDual.ofDual d₁ := hlt
        have h1 : f (OrderDual.ofDual d₂ + 1) ≤ f (OrderDual.ofDual d₁) :=
          hf.monotone (Nat.succ_le_of_lt hlt')
        have h2 : f (OrderDual.ofDual d₁) < f (OrderDual.ofDual d₁ + 1) :=
          hf (Nat.lt_succ_self _)
        have h3 : f (OrderDual.ofDual d₂) < f (OrderDual.ofDual d₂ + 1) :=
          hf (Nat.lt_succ_self _)
        omega
      · simp only [ofLex_toLex] at heq hlt
        subst heq
        have : k₁.1 < k₂.1 := hlt
        have h2 : f (OrderDual.ofDual d₁) < f (OrderDual.ofDual d₁ + 1) :=
          hf (Nat.lt_succ_self _)
        omega
    · obtain ⟨⟨d₁, k₁⟩, rfl⟩ := toLex.surjective p
      change f 0 - 1 - j.1 < f (OrderDual.ofDual d₁ + 1) - 1 - k₁.1
      have h0 : f 0 ≤ f (OrderDual.ofDual d₁) := hf.monotone (Nat.zero_le _)
      have h1 : f (OrderDual.ofDual d₁) < f (OrderDual.ofDual d₁ + 1) := hf (Nat.lt_succ_self _)
      omega
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr q i))
    · have hij : i < j := Sum.Lex.inr_lt_inr_iff.mp hxy
      have hij' : i.1 < j.1 := hij
      change f 0 - 1 - j.1 < f 0 - 1 - i.1
      omega
  have hSurj : Function.Surjective g := by
    intro d
    let m := OrderDual.ofDual d
    by_cases hlt : m < f 0
    · refine ⟨Sum.inrₗ ⟨f 0 - 1 - m, by omega⟩, ?_⟩
      change OrderDual.toDual (f 0 - 1 - (f 0 - 1 - m)) = d
      have : f 0 - 1 - (f 0 - 1 - m) = m := by omega
      rw [this]; rfl
    · have hExistsAll : ∀ k : ℕ, ¬ k < f 0 → ∃ p : ℕ, f p ≤ k ∧ k < f (p + 1) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h01 : f 0 < f (0 + 1) := hf (Nat.lt_succ_self 0)
          exact ⟨0, by omega, by omega⟩
        | succ k' ih =>
          intro hk
          by_cases hlt' : k' < f 0
          · have h01 : f 0 < f (0 + 1) := hf (Nat.lt_succ_self 0)
            exact ⟨0, by omega, by omega⟩
          · obtain ⟨p, hp1, hp2⟩ := ih hlt'
            by_cases hEq : k' + 1 = f (p + 1)
            · have hstep : f (p + 1) < f (p + 1 + 1) := hf (Nat.lt_succ_self (p + 1))
              exact ⟨p + 1, by omega, by omega⟩
            · exact ⟨p, by omega, by omega⟩
      obtain ⟨p, hp1, hp2⟩ := hExistsAll m hlt
      have hBound : f (p + 1) - 1 - m < f (p + 1) - f p := by omega
      refine ⟨Sum.inlₗ (toLex (⟨OrderDual.toDual p, ⟨f (p + 1) - 1 - m, hBound⟩⟩ :
        Σ d : ℕᵒᵈ, Fin (f (OrderDual.ofDual d + 1) - f (OrderDual.ofDual d)))), ?_⟩
      change OrderDual.toDual (f (p + 1) - 1 - (f (p + 1) - 1 - m)) = d
      have : f (p + 1) - 1 - (f (p + 1) - 1 - m) = m := by omega
      rw [this]; rfl
  exact orderIsoOfStrictMonoSurj g hMono hSurj

/-- Split `ℕᵒᵈ` by positive period `m₁` and suffix length `m₂`. -/
private noncomputable def natDualSplitPeriodSuffix (m₁ m₂ : ℕ) (hm₁ : 0 < m₁) :
    ((Σₗ _ : ℕᵒᵈ, Fin m₁) ⊕ₗ Fin m₂) ≃o ℕᵒᵈ := by
  let g : ((Σₗ _ : ℕᵒᵈ, Fin m₁) ⊕ₗ Fin m₂) → ℕᵒᵈ := fun x =>
    match ofLex x with
    | Sum.inl p =>
        OrderDual.toDual (m₂ + (OrderDual.ofDual (ofLex p).1 + 1) * m₁ - 1 - (ofLex p).2.1)
    | Sum.inr i => OrderDual.toDual (m₂ - 1 - i.1)
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨p | i, rfl⟩ := toLex.surjective x <;> obtain ⟨q | j, rfl⟩ := toLex.surjective y
    · have hpq := sigmaLex_const_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
      obtain ⟨⟨d₁, k₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨d₂, k₂⟩, rfl⟩ := toLex.surjective q
      change m₂ + (OrderDual.ofDual d₂ + 1) * m₁ - 1 - k₂.1 <
        m₂ + (OrderDual.ofDual d₁ + 1) * m₁ - 1 - k₁.1
      rcases hpq with hlt | ⟨heq, hlt⟩
      · have hlt' : OrderDual.ofDual d₂ < OrderDual.ofDual d₁ := hlt
        have hmul : (OrderDual.ofDual d₂ + 2) * m₁ ≤ (OrderDual.ofDual d₁ + 1) * m₁ :=
          Nat.mul_le_mul_right m₁ (by omega)
        have hstep : (OrderDual.ofDual d₂ + 2) * m₁ = (OrderDual.ofDual d₂ + 1) * m₁ + m₁ := by
          have h2 : OrderDual.ofDual d₂ + 2 = (OrderDual.ofDual d₂ + 1) + 1 := by omega
          rw [h2, Nat.add_mul, Nat.one_mul]
        have hpos : 1 ≤ (OrderDual.ofDual d₂ + 1) * m₁ := Nat.mul_pos (Nat.succ_pos _) hm₁
        omega
      · simp only [ofLex_toLex] at heq hlt
        subst heq
        have : k₁.1 < k₂.1 := hlt
        have hpos : m₁ ≤ (OrderDual.ofDual d₁ + 1) * m₁ :=
          Nat.le_mul_of_pos_left m₁ (Nat.succ_pos _)
        omega
    · obtain ⟨⟨d₁, k₁⟩, rfl⟩ := toLex.surjective p
      change m₂ - 1 - j.1 < m₂ + (OrderDual.ofDual d₁ + 1) * m₁ - 1 - k₁.1
      have hpos : m₁ ≤ (OrderDual.ofDual d₁ + 1) * m₁ :=
        Nat.le_mul_of_pos_left m₁ (Nat.succ_pos _)
      omega
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr q i))
    · have hij : i < j := Sum.Lex.inr_lt_inr_iff.mp hxy
      have hij' : i.1 < j.1 := hij
      change m₂ - 1 - j.1 < m₂ - 1 - i.1
      omega
  have hSurj : Function.Surjective g := by
    intro d
    let m := OrderDual.ofDual d
    by_cases hlt : m < m₂
    · refine ⟨Sum.inrₗ ⟨m₂ - 1 - m, by omega⟩, ?_⟩
      change OrderDual.toDual (m₂ - 1 - (m₂ - 1 - m)) = d
      have : m₂ - 1 - (m₂ - 1 - m) = m := by omega
      rw [this]; rfl
    · let q := (m - m₂) / m₁
      let rem := (m - m₂) % m₁
      have hdiv : q * m₁ + rem = m - m₂ := by
        have := Nat.div_add_mod (m - m₂) m₁
        rw [Nat.mul_comm] at this
        exact this
      have hrem : rem < m₁ := Nat.mod_lt _ hm₁
      refine ⟨Sum.inlₗ (toLex ⟨OrderDual.toDual q, ⟨m₁ - 1 - rem, by omega⟩⟩), ?_⟩
      change OrderDual.toDual (m₂ + (q + 1) * m₁ - 1 - (m₁ - 1 - rem)) = d
      have hstep : (q + 1) * m₁ = q * m₁ + m₁ := by rw [Nat.add_mul, Nat.one_mul]
      have : m₂ + (q + 1) * m₁ - 1 - (m₁ - 1 - rem) = m := by omega
      rw [this]; rfl
  exact orderIsoOfStrictMonoSurj g hMono hSurj

/-- Inductive step proving `chainType (r + 1) M.omegaStarPow = omegaStarType (chainType (r + 1) M)`
assuming exactness of `omegaStarType` at rank `r`. -/
theorem omegaStarStep_exact {k r n : ℕ}
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    chainType (r + 1) M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
      omegaStarType (chainType (r + 1) M Fin.elim0 V) := by
  rw [omegaStarType_succ]
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)
  · -- FO extensions
    ext s
    rw [mem_chainType_foSet, Finset.mem_image]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨⟨d₀, c⟩, rfl⟩ := toLex.surjective a
      have hd : d₀ = OrderDual.toDual (OrderDual.ofDual d₀) := rfl
      rw [hd, omegaStarPow_fo_at M V (OrderDual.ofDual d₀) c, ihOmegaStar M V,
          ← chainType_proj r M Fin.elim0 V]
      exact ⟨(chainType r M (Fin.snoc Fin.elim0 c) V,
          finPowType (chainType r M Fin.elim0 V) (OrderDual.ofDual d₀)),
        Finset.mem_product.mpr ⟨(mem_chainType_foSet _ _ _ _).mpr ⟨c, rfl⟩,
          by rw [chainType_proj]; exact finPowType_mem_starClosure_realized M V _⟩,
        by rw [chainType_proj]⟩
    · rintro ⟨⟨p₁, p₂⟩, hprod, rfl⟩
      rcases Finset.mem_product.mp hprod with ⟨hp₁, hp₂⟩
      rw [chainType_proj] at hp₂
      have hPow : ∃ m₀ : ℕ, finPowType (chainType r M Fin.elim0 V) m₀ = p₂ := by
        refine starClosure_ind
          (P := fun t => ∃ m₀ : ℕ, finPowType (chainType r M Fin.elim0 V) m₀ = t)
          ⟨0, finPowType_zero _⟩ ?_ ?_ p₂ hp₂
        · intro t ht
          rw [Finset.mem_singleton.mp ht]
          exact ⟨1, finPowType_one_realized M V⟩
        · rintro t₁ t₂ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
          exact ⟨m₁ + m₂, finPowType_add_realized M V m₁ m₂⟩
      obtain ⟨m₀, rfl⟩ := hPow
      obtain ⟨c, rfl⟩ := (mem_chainType_foSet _ _ _ _).mp hp₁
      refine ⟨toLex ⟨OrderDual.toDual m₀, c⟩, ?_⟩
      rw [omegaStarPow_fo_at M V m₀ c, ihOmegaStar M V, chainType_proj]
  · -- SO extensions
    ext s
    rw [mem_chainType_soSet, Finset.mem_image]
    constructor
    · rintro ⟨S, rfl⟩
      let segSet : (hi d : ℕ) → Set (M.finPow d).carrier := fun hi d =>
        { p | toLex (⟨OrderDual.toDual (hi - 1 - (ofLex p).1.1), (ofLex p).2⟩ :
            Σ _ : ℕᵒᵈ, M.carrier) ∈ S }
      let colFn : ℕ → ℕ → MSOType k r 0 (n + 1) := fun i j =>
        chainType r (M.finPow (j - i)) Fin.elim0
          (Fin.snoc (liftSetsFinPow M V (j - i)) (segSet j (j - i)))
      obtain ⟨col, f, hfMono, hfCol⟩ := ramsey_pairs colFn
      have hColMem : col ∈ plusClosure (chainType (r + 1) M Fin.elim0 V).2.2 := by
        rw [← hfCol 0 1 Nat.zero_lt_one]
        have hpos : 0 < f 1 - f 0 := Nat.sub_pos_of_lt (hfMono Nat.zero_lt_one)
        dsimp only [colFn]
        generalize hsub : f 1 - f 0 = d at hpos ⊢
        cases d with
        | zero => omega
        | succ d' => exact finPow_so_mem_plusClosure M V d' _
      have hSuffMem : colFn 0 (f 0) ∈ starClosure (chainType (r + 1) M Fin.elim0 V).2.2 := by
        simpa [colFn] using finPow_so_mem_starClosure M V (f 0) (segSet (f 0) (f 0))
      refine ⟨(col, colFn 0 (f 0)), Finset.mem_product.mpr ⟨hColMem, hSuffMem⟩, ?_⟩
      symm
      let eIdx := natDualSplitBySeq f hfMono
      have hSplit := chainType_sigmaSum_of_sigmaSum (r := r) eIdx M
        (Fin.snoc (liftSetsOmegaStar M V) S)
      refine hSplit.trans ?_
      congr 1
      · let B₀ : Chain.{0} k := M.finPow (f 1 - f 0)
        let VB₀ : Fin (n + 1) → Set B₀.carrier :=
          Fin.snoc (liftSetsFinPow M V (f 1 - f 0)) (segSet (f 1) (f 1 - f 0))
        have hColEq : col = chainType r B₀ Fin.elim0 VB₀ := (hfCol 0 1 Nat.zero_lt_one).symm
        rw [hColEq, ← ihOmegaStar B₀ VB₀]
        apply chainType_sigmaSum_congr
        intro d
        have hpEq : colFn (f (OrderDual.ofDual d)) (f (OrderDual.ofDual d + 1)) = col :=
          hfCol (OrderDual.ofDual d) (OrderDual.ofDual d + 1) (Nat.lt_succ_self _)
        let Vfull : Fin (n + 1) → Set (Chain.sigmaSum (fun _ : ℕᵒᵈ => M)).carrier :=
          Fin.snoc (liftSetsOmegaStar M V) S
        have hL :
            chainType r
              (Chain.sigmaSum fun _ : Fin (f (OrderDual.ofDual d + 1) -
                f (OrderDual.ofDual d)) => M) Fin.elim0
              (sigmaLiftSets
                (fun c : ℕᵒᵈ => Chain.sigmaSum fun _ : Fin (f (OrderDual.ofDual c + 1) -
                  f (OrderDual.ofDual c)) => M)
                (fun j => { q | toLex
                  (⟨eIdx (Sum.inlₗ (toLex ⟨(ofLex q).1, (ofLex (ofLex q).2).1⟩)),
                    (ofLex (ofLex q).2).2⟩ : Σ _ : ℕᵒᵈ, M.carrier) ∈ Vfull j }) d) =
            colFn (f (OrderDual.ofDual d)) (f (OrderDual.ofDual d + 1)) := by
          dsimp only [colFn]
          congr 1
          funext j
          refine Fin.lastCases ?_ ?_ j
          · ext q
            rw [mem_sigmaLiftSets]
            refine (mem_snoc_last (liftSetsOmegaStar M V) S _).trans ?_
            refine Iff.trans ?_
              (mem_snoc_last (liftSetsFinPow M V (f (OrderDual.ofDual d + 1) -
                f (OrderDual.ofDual d)))
                (segSet (f (OrderDual.ofDual d + 1)) (f (OrderDual.ofDual d + 1) -
                  f (OrderDual.ofDual d))) _).symm
            rfl
          · intro j₀; ext q
            rw [mem_sigmaLiftSets]
            exact (mem_snoc_castSucc (liftSetsOmegaStar M V) S j₀ _).trans
              (mem_snoc_castSucc (liftSetsFinPow M V (f (OrderDual.ofDual d + 1) -
                f (OrderDual.ofDual d)))
                (segSet (f (OrderDual.ofDual d + 1)) (f (OrderDual.ofDual d + 1) -
                  f (OrderDual.ofDual d))) j₀ _).symm
        have hR :
            chainType r B₀ Fin.elim0
              (sigmaLiftSets (fun _ : ℕᵒᵈ => B₀) (liftSetsOmegaStar B₀ VB₀) d) =
            chainType r B₀ Fin.elim0 VB₀ := by
          congr 1
          funext j
          ext q
          exact (mem_sigmaLiftSets (fun _ : ℕᵒᵈ => B₀) (liftSetsOmegaStar B₀ VB₀) d j q).trans
            Iff.rfl
        exact hL.trans (hpEq.trans (hColEq.trans hR.symm))
      · dsimp only [colFn]
        have hsub0 : f 0 - 0 = f 0 := Nat.sub_zero _
        rw [hsub0]
        congr 1
        funext j
        refine Fin.lastCases ?_ ?_ j
        · ext p
          refine (mem_snoc_last (liftSetsOmegaStar M V) S _).trans ?_
          refine Iff.trans ?_
            (mem_snoc_last (liftSetsFinPow M V (f 0)) (segSet (f 0) (f 0)) _).symm
          rfl
        · intro j₀; ext p
          exact (mem_snoc_castSucc (liftSetsOmegaStar M V) S j₀ _).trans
            (mem_snoc_castSucc (liftSetsFinPow M V (f 0)) (segSet (f 0) (f 0)) j₀ _).symm
    · rintro ⟨⟨p₁, p₂⟩, hprod, rfl⟩
      rcases Finset.mem_product.mp hprod with ⟨hp₁, hp₂⟩
      obtain ⟨m₁, hm₁, S₁, rfl⟩ := exists_finPow_of_mem_plusClosure M V hp₁
      obtain ⟨m₂, S₂, rfl⟩ := exists_finPow_of_mem_starClosure M V hp₂
      let eIdx := natDualSplitPeriodSuffix m₁ m₂ hm₁
      let S : Set M.omegaStarPow.carrier :=
        { z | match ofLex (eIdx.symm (ofLex z).1) with
              | Sum.inl p => toLex (⟨(ofLex p).2, (ofLex z).2⟩ : Σ _ : Fin m₁, M.carrier) ∈ S₁
              | Sum.inr i => toLex (⟨i, (ofLex z).2⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂ }
      refine ⟨S, ?_⟩
      have hSplit := chainType_sigmaSum_of_sigmaSum (r := r) eIdx M
        (Fin.snoc (liftSetsOmegaStar M V) S)
      refine hSplit.trans ?_
      rw [← ihOmegaStar (M.finPow m₁) (Fin.snoc (liftSetsFinPow M V m₁) S₁)]
      congr 1
      · congr 1
        funext j
        refine Fin.lastCases ?_ ?_ j
        · ext p
          obtain ⟨⟨d, q⟩, rfl⟩ := toLex.surjective p
          obtain ⟨⟨j', a⟩, rfl⟩ := toLex.surjective q
          refine (mem_snoc_last (liftSetsOmegaStar M V) S _).trans ?_
          refine Iff.trans ?_ (mem_snoc_last (liftSetsFinPow M V m₁) S₁ _).symm
          have hInv : eIdx.symm (eIdx (Sum.inlₗ (toLex (⟨d, j'⟩ : Σ _ : ℕᵒᵈ, Fin m₁)))) =
              Sum.inlₗ (toLex ⟨d, j'⟩) := eIdx.symm_apply_apply _
          change (match ofLex (eIdx.symm (eIdx (Sum.inlₗ (toLex (⟨d, j'⟩ : Σ _ : ℕᵒᵈ, Fin m₁)))))
            with
            | Sum.inl r => toLex (⟨(ofLex r).2, a⟩ : Σ _ : Fin m₁, M.carrier) ∈ S₁
            | Sum.inr i => toLex (⟨i, a⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂) ↔ _
          rw [hInv]
          rfl
        · intro j₀; ext p
          exact (mem_snoc_castSucc (liftSetsOmegaStar M V) S j₀ _).trans
            (mem_snoc_castSucc (liftSetsFinPow M V m₁) S₁ j₀ _).symm
      · congr 1
        funext j
        refine Fin.lastCases ?_ ?_ j
        · ext p
          refine (mem_snoc_last (liftSetsOmegaStar M V) S _).trans ?_
          refine Iff.trans ?_ (mem_snoc_last (liftSetsFinPow M V m₂) S₂ _).symm
          have hInv : eIdx.symm (eIdx (Sum.inrₗ (ofLex p).1)) = Sum.inrₗ (ofLex p).1 :=
            eIdx.symm_apply_apply _
          change (match ofLex (eIdx.symm (eIdx (Sum.inrₗ (ofLex p).1))) with
            | Sum.inl r => toLex (⟨(ofLex r).2, (ofLex p).2⟩ : Σ _ : Fin m₁, M.carrier) ∈ S₁
            | Sum.inr i => toLex (⟨i, (ofLex p).2⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂) ↔ _
          rw [hInv]
          rfl
        · intro j₀; ext p
          exact (mem_snoc_castSucc (liftSetsOmegaStar M V) S j₀ _).trans
            (mem_snoc_castSucc (liftSetsFinPow M V m₂) S₂ j₀ _).symm

/-! ### First-Order Extension Set of `Chain.shuffle` -/

/-- The open ray `(-∞, q₀)` in `ℚ` with `denseRatColor hm` is densely colored without endpoints. -/
theorem isDenselyColored_rat_lt {m : ℕ} (hm : 0 < m) (q₀ : ℚ) :
    IsDenselyColored (fun x : { q : ℚ // q < q₀ } => denseRatColor hm x.1) := by
  rw [isDenselyColored_iff]
  have hRat := isDenselyColored_iff.mp (isDenselyColored_denseRatColor hm)
  refine ⟨⟨⟨q₀ - 1, by linarith⟩⟩, ⟨fun ⟨x, hx⟩ => ⟨⟨x - 1, by linarith⟩, by
    change x - 1 < x; linarith⟩⟩,
    ⟨fun ⟨x, hx⟩ => ⟨⟨(x + q₀) / 2, by linarith⟩, by change x < (x + q₀) / 2; linarith⟩⟩, ?_⟩
  intro i ⟨a, ha⟩ ⟨b, hb⟩ hab
  obtain ⟨z, haz, hzb, hcz⟩ := hRat.2.2.2 i a b hab
  exact ⟨⟨z, lt_trans hzb hb⟩, haz, hzb, hcz⟩

/-- The open ray `(q₀, ∞)` in `ℚ` with `denseRatColor hm` is densely colored without endpoints. -/
theorem isDenselyColored_rat_gt {m : ℕ} (hm : 0 < m) (q₀ : ℚ) :
    IsDenselyColored (fun x : { q : ℚ // q₀ < q } => denseRatColor hm x.1) := by
  rw [isDenselyColored_iff]
  have hRat := isDenselyColored_iff.mp (isDenselyColored_denseRatColor hm)
  refine ⟨⟨⟨q₀ + 1, by linarith⟩⟩,
    ⟨fun ⟨x, hx⟩ => ⟨⟨(q₀ + x) / 2, by linarith⟩, by change (q₀ + x) / 2 < x; linarith⟩⟩,
    ⟨fun ⟨x, hx⟩ => ⟨⟨x + 1, by linarith⟩, by change x < x + 1; linarith⟩⟩, ?_⟩
  intro i ⟨a, ha⟩ ⟨b, hb⟩ hab
  obtain ⟨z, haz, hzb, hcz⟩ := hRat.2.2.2 i a b hab
  exact ⟨⟨z, lt_trans ha haz⟩, haz, hzb, hcz⟩

/-- Split a generalized sum over `ℚ` at a point `q₀ : ℚ`. -/
private noncomputable def ratSplitEquiv {k : ℕ} (G : ℚ → Chain.{0} k) (q₀ : ℚ) :
    ChainEquiv
      ((Chain.sigmaSum fun x : { q : ℚ // q < q₀ } => G x.1).sum
        ((G q₀).sum (Chain.sigmaSum fun x : { q : ℚ // q₀ < q } => G x.1)))
      (Chain.sigmaSum G) := by
  let ML := Chain.sigmaSum fun x : { q : ℚ // q < q₀ } => G x.1
  let MR := Chain.sigmaSum fun x : { q : ℚ // q₀ < q } => G x.1
  let g : (ML.sum ((G q₀).sum MR)).carrier → (Chain.sigmaSum G).carrier := fun x =>
    match ofLex x with
    | Sum.inl p => toLex ⟨(ofLex p).1.1, (ofLex p).2⟩
    | Sum.inr y => match ofLex y with
      | Sum.inl a => toLex ⟨q₀, a⟩
      | Sum.inr p => toLex ⟨(ofLex p).1.1, (ofLex p).2⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨p | y₁, rfl⟩ := toLex.surjective x <;> obtain ⟨q | y₂, rfl⟩ := toLex.surjective y
    · obtain ⟨⟨⟨q₁, h₁⟩, a₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨⟨q₂, h₂⟩, a₂⟩, rfl⟩ := toLex.surjective q
      have hpq := sigmaLex_toLex_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
      apply sigmaLex_toLex_lt_iff.mpr
      rcases hpq with hlt | ⟨heq, hlt⟩
      · exact Or.inl hlt
      · have hq : q₁ = q₂ := congrArg Subtype.val heq
        subst hq
        exact Or.inr ⟨rfl, hlt⟩
    · obtain ⟨a₂ | q₂, rfl⟩ := toLex.surjective y₂
      · exact sigmaLex_lt_iff.mpr (Or.inl (ofLex p).1.2)
      · exact sigmaLex_lt_iff.mpr (Or.inl (lt_trans (ofLex p).1.2 (ofLex q₂).1.2))
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr q y₁))
    · have hy : y₁ < y₂ := Sum.Lex.inr_lt_inr_iff.mp hxy
      obtain ⟨a₁ | p₁, rfl⟩ := toLex.surjective y₁ <;>
        obtain ⟨a₂ | p₂, rfl⟩ := toLex.surjective y₂
      · exact sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, Sum.Lex.inl_lt_inl_iff.mp hy⟩)
      · exact sigmaLex_lt_iff.mpr (Or.inl (ofLex p₂).1.2)
      · exact absurd hy (not_lt_of_ge (Sum.Lex.inl_le_inr a₂ p₁))
      · obtain ⟨⟨⟨q₁, h₁⟩, a₁⟩, rfl⟩ := toLex.surjective p₁
        obtain ⟨⟨⟨q₂, h₂⟩, a₂⟩, rfl⟩ := toLex.surjective p₂
        have hpq := sigmaLex_toLex_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hy)
        apply sigmaLex_toLex_lt_iff.mpr
        rcases hpq with hlt | ⟨heq, hlt⟩
        · exact Or.inl hlt
        · have hq : q₁ = q₂ := congrArg Subtype.val heq
          subst hq
          exact Or.inr ⟨rfl, hlt⟩
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨q, a⟩, rfl⟩ := toLex.surjective y
    rcases lt_trichotomy q q₀ with hlt | rfl | hgt
    · exact ⟨Sum.inlₗ (toLex ⟨⟨q, hlt⟩, a⟩), rfl⟩
    · exact ⟨Sum.inrₗ (Sum.inlₗ a), rfl⟩
    · exact ⟨Sum.inrₗ (Sum.inrₗ (toLex ⟨⟨q, hgt⟩, a⟩)), rfl⟩
  have hPred : ∀ p x, (Chain.sigmaSum G).pred p (g x) ↔ (ML.sum ((G q₀).sum MR)).pred p x := by
    intro p x
    obtain ⟨q | y, rfl⟩ := toLex.surjective x
    · rfl
    · obtain ⟨a | q, rfl⟩ := toLex.surjective y <;> rfl
  exact chainEquivOfStrictMonoSurj g hMono hSurj hPred

/-- Color-preserving order isomorphism induces equality of `chainType` on `Chain.sigmaSum` with
uniformly lifted set parameters. -/
theorem chainType_sigmaSum_colorIso {k r m n : ℕ} {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
    (e : ι ≃o κ) (c₁ : ι → Fin m) (c₂ : κ → Fin m) (hc : ∀ i, c₂ (e i) = c₁ i)
    (F : Fin m → Chain.{0} k) (VF : ∀ j : Fin m, Fin n → Set (F j).carrier) :
    chainType r (Chain.sigmaSum fun i : ι => F (c₁ i)) Fin.elim0
        (fun j => { p | (ofLex p).2 ∈ VF (c₁ (ofLex p).1) j }) =
      chainType r (Chain.sigmaSum fun y : κ => F (c₂ y)) Fin.elim0
        (fun j => { p | (ofLex p).2 ∈ VF (c₂ (ofLex p).1) j }) := by
  symm
  refine (chainType_sigmaSum_reindex (r := r) e (fun y => F (c₂ y)) _).trans ?_
  apply chainType_sigmaSum_congr
  intro i
  have hAux : ∀ (j₁ j₂ : Fin m) (hj : j₁ = j₂)
      (V₁ : Fin n → Set (F j₁).carrier) (V₂ : Fin n → Set (F j₂).carrier),
      (∀ s, V₁ s = cast (congrArg (fun j => Set (F j).carrier) hj.symm) (V₂ s)) →
      chainType r (F j₁) Fin.elim0 V₁ = chainType r (F j₂) Fin.elim0 V₂ := by
    intro j₁ j₂ hj V₁ V₂ hV
    subst hj
    congr 1; funext s; exact hV s
  apply hAux _ _ (hc i)
  intro s
  have h1 : sigmaLiftSets ((fun y : κ => F (c₂ y)) ∘ e)
      (fun j => { p | toLex (⟨e (ofLex p).1, (ofLex p).2⟩ : Σ y, (F (c₂ y)).carrier) ∈
        { q | (ofLex q).2 ∈ VF (c₂ (ofLex q).1) j } }) i s = VF (c₂ (e i)) s := by
    ext a
    exact (mem_sigmaLiftSets ((fun y : κ => F (c₂ y)) ∘ e) _ i s a).trans Iff.rfl
  have h2 : sigmaLiftSets (fun y : ι => F (c₁ y))
      (fun j => { p | (ofLex p).2 ∈ VF (c₁ (ofLex p).1) j }) i s = VF (c₁ i) s := by
    ext a
    exact (mem_sigmaLiftSets (fun y : ι => F (c₁ y)) _ i s a).trans Iff.rfl
  refine h1.trans ?_
  refine Eq.trans ?_ (congrArg (cast (congrArg (fun j => Set (F j).carrier) (hc i).symm)) h2.symm)
  have hVF : ∀ (j₁ j₂ : Fin m) (hj : j₁ = j₂),
      VF j₁ s = cast (congrArg (fun j => Set (F j).carrier) hj.symm) (VF j₂ s) := by
    rintro j₁ _ rfl; rfl
  exact hVF _ _ (hc i)

/-- First-order extension set of `Chain.shuffle` at rank `r + 1` assuming exactness of
`shuffleType` at rank `r`. -/
theorem shuffleStep_fo_exact {k r m n : ℕ} (hm : 0 < m)
    (ihShuffle : ∀ {m' n' : ℕ} (hm' : 0 < m') (F' : Fin m' → Chain.{0} k)
      (VF' : ∀ j : Fin m', Fin n' → Set (F' j).carrier),
      chainType r (Chain.shuffle hm' F') Fin.elim0 (liftSetsShuffle hm' F' VF') =
        shuffleType (Finset.univ.image fun j => chainType r (F' j) Fin.elim0 (VF' j)))
    (F : Fin m → Chain.{0} k) (VF : ∀ j : Fin m, Fin n → Set (F j).carrier) :
    (chainType (r + 1) (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF)).2.1 =
      ((Finset.univ.image fun j => chainType (r + 1) (F j) Fin.elim0 (VF j)).biUnion
          fun t => t.2.1).image
        (fun s => addType
          (shuffleType ((Finset.univ.image fun j =>
            chainType (r + 1) (F j) Fin.elim0 (VF j)).image MSOType.proj))
          (addType s
            (shuffleType ((Finset.univ.image fun j =>
              chainType (r + 1) (F j) Fin.elim0 (VF j)).image MSOType.proj)))) := by
  have _ : Countable ℚ := countable_rat
  have hImgProj : (Finset.univ.image fun j : Fin m =>
      chainType (r + 1) (F j) Fin.elim0 (VF j)).image MSOType.proj =
      Finset.univ.image fun j : Fin m => chainType r (F j) Fin.elim0 (VF j) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, (chainType_proj r (F j) Fin.elim0 (VF j)).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, chainType_proj r (F j) Fin.elim0 (VF j)⟩
  rw [hImgProj, ← ihShuffle hm F VF]
  have hAt : ∀ (q₀ : ℚ) (c : (F (denseRatColor hm q₀)).carrier),
      chainType r (Chain.shuffle hm F)
          (Fin.snoc Fin.elim0 (toLex (⟨q₀, c⟩ : Σ q : ℚ, (F (denseRatColor hm q)).carrier)))
          (liftSetsShuffle hm F VF) =
        addType (chainType r (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF))
          (addType (chainType r (F (denseRatColor hm q₀)) (Fin.snoc Fin.elim0 c)
              (VF (denseRatColor hm q₀)))
            (chainType r (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF))) := by
    intro q₀ c
    obtain ⟨eL, heL⟩ := cantor_back_and_forth (isDenselyColored_rat_lt hm q₀)
      (isDenselyColored_denseRatColor hm)
    obtain ⟨eR, heR⟩ := cantor_back_and_forth (isDenselyColored_rat_gt hm q₀)
      (isDenselyColored_denseRatColor hm)
    let ML := Chain.sigmaSum (fun x : { q : ℚ // q < q₀ } => F (denseRatColor hm x.1))
    let MR := Chain.sigmaSum (fun x : { q : ℚ // q₀ < q } => F (denseRatColor hm x.1))
    let eSplit := ratSplitEquiv (fun q : ℚ => F (denseRatColor hm q)) q₀
    let VL : Fin n → Set ML.carrier := fun i =>
      { p | (ofLex p).2 ∈ VF (denseRatColor hm (ofLex p).1.1) i }
    let VR : Fin n → Set MR.carrier := fun i =>
      { p | (ofLex p).2 ∈ VF (denseRatColor hm (ofLex p).1.1) i }
    have hMLType : chainType r ML Fin.elim0 VL =
        chainType r (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF) :=
      chainType_sigmaSum_colorIso eL (fun x => denseRatColor hm x.1) (denseRatColor hm) heL F VF
    have hMRType : chainType r MR Fin.elim0 VR =
        chainType r (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF) :=
      chainType_sigmaSum_colorIso eR (fun x => denseRatColor hm x.1) (denseRatColor hm) heR F VF
    have hRhsEq :
        addType (chainType r (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF))
          (addType (chainType r (F (denseRatColor hm q₀)) (Fin.snoc Fin.elim0 c)
              (VF (denseRatColor hm q₀)))
            (chainType r (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF))) =
        addType (chainType r ML Fin.elim0 VL)
          (addType (chainType r (F (denseRatColor hm q₀)) (Fin.snoc Fin.elim0 c)
              (VF (denseRatColor hm q₀)))
            (chainType r MR Fin.elim0 VR)) := by
      rw [hMLType, hMRType]
    rw [hRhsEq,
        ← chainType_sum r (F (denseRatColor hm q₀)) MR (Fin.snoc Fin.elim0 c) Fin.elim0
          (VF (denseRatColor hm q₀)) VR,
        ← chainType_sum r ML ((F (denseRatColor hm q₀)).sum MR) Fin.elim0
          (Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c) (Sum.inrₗ ∘ Fin.elim0)) VL _,
        ← chainType_congr eSplit r]
    congr 1
    · funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      have h0 : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
      have hsnoc : Fin.snoc (α := fun _ => (F (denseRatColor hm q₀)).carrier)
          Fin.elim0 c (0 : Fin 1) = c := by
        rw [h0]
        exact Fin.snoc_last (α := fun _ => (F (denseRatColor hm q₀)).carrier) c Fin.elim0
      have hz : (0 : Fin (0 + (1 + 0))) = Fin.natAdd 0 (Fin.castAdd 0 (0 : Fin 1)) := by
        ext; simp
      have h2 : Fin.append (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → ML.carrier))
          (Sum.inrₗ ∘ Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c)
            (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → MR.carrier)))
          (0 : Fin (0 + (1 + 0))) = Sum.inrₗ (Sum.inlₗ c) := by
        rw [hz, Fin.append_right, Function.comp_apply, Fin.append_left, Function.comp_apply, hsnoc]
      have hLhs : Fin.snoc (α := fun _ => (Chain.shuffle hm F).carrier) Fin.elim0
          (toLex (⟨q₀, c⟩ : Σ q : ℚ, (F (denseRatColor hm q)).carrier)) (0 : Fin 1) =
          toLex (⟨q₀, c⟩ : Σ q : ℚ, (F (denseRatColor hm q)).carrier) := by
        rw [h0]
        exact Fin.snoc_last (α := fun _ => (Chain.shuffle hm F).carrier)
          (toLex (⟨q₀, c⟩ : Σ q : ℚ, (F (denseRatColor hm q)).carrier)) Fin.elim0
      have hRhs : eSplit.toOrderIso
          (Fin.append (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → ML.carrier))
            (Sum.inrₗ ∘ Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c)
              (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → MR.carrier)))
            (0 : Fin (0 + (1 + 0)))) =
          toLex (⟨q₀, c⟩ : Σ q : ℚ, (F (denseRatColor hm q)).carrier) :=
        (congrArg eSplit.toOrderIso h2).trans rfl
      exact hLhs.trans hRhs.symm
    · funext j
      ext z
      constructor
      · intro hz
        refine ⟨eSplit.toOrderIso.symm z, ?_, eSplit.toOrderIso.apply_symm_apply z⟩
        have hz' : eSplit.toOrderIso (eSplit.toOrderIso.symm z) ∈ liftSetsShuffle hm F VF j :=
          (eSplit.toOrderIso.apply_symm_apply z).symm ▸ hz
        obtain ⟨p | q, hsym⟩ := toLex.surjective (eSplit.toOrderIso.symm z)
        · left
          refine ⟨p, ?_, hsym⟩
          have hEq := congrArg eSplit.toOrderIso hsym
          have hz2 : eSplit.toOrderIso (Sum.inlₗ p) ∈ liftSetsShuffle hm F VF j := hEq.symm ▸ hz'
          exact hz2
        · right
          refine ⟨q, ?_, hsym⟩
          obtain ⟨a' | p', hq⟩ := toLex.surjective q
          · left
            refine ⟨a', ?_, hq⟩
            have hEq : eSplit.toOrderIso (Sum.inrₗ (Sum.inlₗ a')) =
                eSplit.toOrderIso (eSplit.toOrderIso.symm z) :=
              congrArg eSplit.toOrderIso (by rw [← hsym, ← hq]; rfl)
            have hz2 : eSplit.toOrderIso (Sum.inrₗ (Sum.inlₗ a')) ∈ liftSetsShuffle hm F VF j :=
              hEq.symm ▸ hz'
            exact hz2
          · right
            refine ⟨p', ?_, hq⟩
            have hEq : eSplit.toOrderIso (Sum.inrₗ (Sum.inrₗ p')) =
                eSplit.toOrderIso (eSplit.toOrderIso.symm z) :=
              congrArg eSplit.toOrderIso (by rw [← hsym, ← hq]; rfl)
            have hz2 : eSplit.toOrderIso (Sum.inrₗ (Sum.inrₗ p')) ∈ liftSetsShuffle hm F VF j :=
              hEq.symm ▸ hz'
            exact hz2
      · rintro ⟨w, hw, rfl⟩
        rcases hw with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · exact hp
        · rcases hq with ⟨a', ha', rfl⟩ | ⟨p', hp', rfl⟩
          · exact ha'
          · exact hp'
  ext s
  rw [mem_chainType_foSet, Finset.mem_image]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨q₀, c⟩, rfl⟩ := toLex.surjective a
    rw [hAt q₀ c]
    refine ⟨chainType r (F (denseRatColor hm q₀)) (Fin.snoc Fin.elim0 c)
        (VF (denseRatColor hm q₀)), ?_, rfl⟩
    rw [Finset.mem_biUnion]
    exact ⟨chainType (r + 1) (F (denseRatColor hm q₀)) Fin.elim0 (VF (denseRatColor hm q₀)),
      Finset.mem_image.mpr ⟨denseRatColor hm q₀, Finset.mem_univ _, rfl⟩,
      (mem_chainType_foSet _ _ _ _).mpr ⟨c, rfl⟩⟩
  · rintro ⟨s₀, hs₀, rfl⟩
    rw [Finset.mem_biUnion] at hs₀
    obtain ⟨t, htImg, hs₀Mem⟩ := hs₀
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htImg
    obtain ⟨c, rfl⟩ := (mem_chainType_foSet _ _ _ _).mp hs₀Mem
    have hRat := isDenselyColored_iff.mp (isDenselyColored_denseRatColor hm)
    obtain ⟨q₀, _, hq₀, hcol⟩ := hRat.2.2.2 j 0 1 zero_lt_one
    have hc : (F j).carrier = (F (denseRatColor hm q₀)).carrier := by rw [hcol]
    refine ⟨toLex ⟨q₀, cast hc c⟩, ?_⟩
    rw [hAt q₀ (cast hc c)]
    congr 2
    revert hc
    cases hcol
    intro _
    rfl

end Papers.arxiv_2605_18248

end
