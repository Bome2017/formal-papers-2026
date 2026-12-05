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

public import Papers.arxiv_2605_18248.Defs
public import Papers.arxiv_2605_18248.Types
public import Papers.arxiv_2605_18248.LocalNormalForm
public import Papers.arxiv_2605_18248.Interpretations
public import Papers.arxiv_2605_18248.CantorShuffle
public import Papers.arxiv_2605_18248.SigmaSum
public import Papers.arxiv_2605_18248.TypeOps
public import Papers.arxiv_2605_18248.OmegaExact
public import Papers.arxiv_2605_18248.OmegaStarExact
public import Papers.arxiv_2605_18248.ShuffleSound
public import Papers.arxiv_2605_18248.ShuffleExact
public import Papers.arxiv_2605_18248.CountableSat
public import Papers.arxiv_2605_18248.Pumpability
public import Papers.arxiv_2605_18248.NoDecrement
public import Papers.arxiv_2605_18248.ReparamOps
public import Papers.arxiv_2605_18248.Reparameterization
public import Papers.arxiv_2605_18248.GrowthRate

/-!
# Decidability of MSO Reparameterization over Countable Chains

Root export module for the Lean 4 formalization of Alexander Rabinovich,
"Decidability of MSO Reparameterization over Countable Chains" (`arXiv:2605.18248`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Papers.arxiv_2605_18248.hintikka_partition_valid`,
  `Papers.arxiv_2605_18248.hintikka_partition_disjoint`,
  `Papers.arxiv_2605_18248.hintikka_equiv_decomp` (Lemma 2.2), and
  `Papers.arxiv_2605_18248.chainSentType_sum` (Proposition 2.3): MSO types, Hintikka
  formulas, and compositionality under chain sums.
- `Papers.arxiv_2605_18248.realize_localNormalForm` (Lemma 2.4): local normal form for
  ordered tuples in chains.
- `Papers.arxiv_2605_18248.interpretation_reparameterization` (Proposition 3.3): lowering
  the dimension of MSO point interpretations over linearly ordered classes via
  reparameterizations.
- `Papers.arxiv_2605_18248.lem_pump_eq` (Lemma 4.2),
  `Papers.arxiv_2605_18248.decrease_dimension` (Lemma 4.4 / Remark 4.5), and
  `Papers.arxiv_2605_18248.lem_no_decrement` (Lemma 4.6): pumpable pairs, dimension
  reduction, and obstruction to decrementing dimension.
- `Papers.arxiv_2605_18248.prop_same_min` (Proposition 4.8) and
  `Papers.arxiv_2605_18248.lem_disj_max` (Lemma 4.9): invariance of minimal dimension under
  projection and maximum dimension of disjunctions.
- `Papers.arxiv_2605_18248.computeMinimalReparam_spec` (Proposition 4.10 / Remark 4.11) and
  `Papers.arxiv_2605_18248.thm_m_dim_reparam` (Theorem 4.1): computability of minimal
  functional coordinate reparameterizations and decidability of `m`-dimensional
  reparameterization over MSO-definable classes of countable chains.
- `Papers.arxiv_2605_18248.th_growth` (Theorem 5.1): polynomial growth rate
  `g_φ(n, C) = Θ(n^d)` with computable degree `d = minReparamDim C φ`.

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate witness on the infinite dense chain `(ℚ, <)` showing that the joint hypotheses
of `th_growth` (Theorem 5.1), `computeMinimalReparam_spec` (Proposition 4.10), and
`thm_m_dim_reparam` (Theorem 4.1) are jointly satisfied for `φ(x₀, x₁) := (x₀ < x₁)` over
all countable `0`-chains (`ψ = ⊤`). -/
theorem witness_reparam_and_growth_on_rat :
    let ψ : ChainMSOSentence 0 := ChainMSOFormula.top
    let φ : ChainMSOFormula 0 2 0 := ChainMSOFormula.lt (0 : Fin 2) 1
    let d := computeGrowthDegree ψ φ
    (∃ (M : CountableChain 0) (_ : M ∈ chainClassOf ψ) (a : Fin 2 → M.carrier),
      a 0 ≠ a 1 ∧ φ.Realize M.toChain a Fin.elim0) ∧
    d = minReparamDim (chainClassOf ψ) φ ∧
    IsTheta (fun n => classGrowth φ n (chainClassOf ψ)) (fun n => n ^ d) ∧
    decideBoundedPreimageReparam ψ φ 2 = true := by
  intro ψ φ d
  have hMem : ratChain ∈ chainClassOf ψ := ChainMSOFormula.realize_top
  have hSat : ∃ (M : CountableChain 0) (_ : M ∈ chainClassOf ψ) (a : Fin 2 → M.carrier),
      φ.Realize M.toChain a Fin.elim0 :=
    ⟨ratChain, hMem, ![(0 : ℚ), (1 : ℚ)], by
      change ((0 : ℚ) < 1); decide⟩
  have hGrowth := th_growth ψ φ hSat
  have hDec : decideBoundedPreimageReparam ψ φ 2 = true := by
    rw [(thm_m_dim_reparam ψ).1 φ 2]
    exact ⟨idReparamFormula φ,
      (idReparamFormula_coord (C := chainClassOf ψ) φ).1.toIsBoundedPreimageReparam⟩
  refine ⟨⟨ratChain, hMem, ![(0 : ℚ), (1 : ℚ)], by decide, by
    change ((0 : ℚ) < 1); decide⟩, hGrowth.1, hGrowth.2, hDec⟩

/-- Non-degenerate witness for Proposition 3.3 (`interpretation_reparameterization`) over the
class of all countable `0`-chains viewed as `chainLanguage 0` structures, with a 2-dimensional
point interpretation `f` whose domain is `{ (x₀, x₁) | x₀ < x₁ }` on `(ℚ, <)`. -/
theorem witness_interpretation_reparameterization :
    let C : Set (LStructure.{0, 0, 0} (chainLanguage 0)) :=
      (fun M : CountableChain 0 => M.toChain.toLStructure) '' Set.univ
    let φ : ChainMSOFormula 0 2 0 := ChainMSOFormula.lt (0 : Fin 2) 1
    let f : MSOInterpretation (chainLanguage 0) (chainLanguage 0) :=
      { Q := Unit
        fintypeQ := inferInstance
        dim := fun _ => 2
        univFormula := fun _ => φ.toRel
        relFormula := fun {l} R _ =>
          match l, R with
          | 1, p => p.elim0
          | 2, () =>
              RelMSOFormula.rel (l := 2) () ![⟨(0 : Fin 2), (0 : Fin 2)⟩, ⟨1, 0⟩] }
    ∃ (h : MSOInterpretation (chainLanguage 0) (chainLanguage 0)),
      h.IsDim 2 ∧ f.EquivOn C h ∧ Nonempty (f.Model ratChain.toChain.toLStructure.carrier) := by
  intro C φ f
  have hC : C = Chain.toLStructure ''
      (CountableChain.toChain '' (Set.univ : Set (CountableChain 0))) := by
    rw [Set.image_image]
  have hOrd : DefinesLinearOrderOn C (chainOrdFormula 0) :=
    hC ▸ definesLinearOrderOn_chains
      (CountableChain.toChain '' (Set.univ : Set (CountableChain 0)))
  have hRep : ∀ q : f.Q, ∃ (rdim : ℕ), rdim ≤ 2 ∧
      ∃ G : RelMSOFormula (chainLanguage 0) (Fin (f.dim q) ⊕ Fin rdim) 0,
        IsRelReparameterization C (f.univFormula q) G := by
    intro q
    exact ⟨2, le_refl 2, (idReparamFormula φ).toRel.reindex (Fin.addCases Sum.inl Sum.inr) id,
      isRelReparameterization_of_isReparameterization
        (idReparamFormula_coord (C := Set.univ) φ).1⟩
  obtain ⟨h, hDim, hEq, _⟩ :=
    interpretation_reparameterization C (chainOrdFormula 0) hOrd f 2 hRep
  refine ⟨h, hDim, hEq, ⟨⟨(), ![(0 : ℚ), (1 : ℚ)], ?_⟩⟩⟩
  exact (ChainMSOFormula.realize_toRel ratChain.toChain φ ![(0 : ℚ), (1 : ℚ)] Fin.elim0).mpr
    (by change ((0 : ℚ) < 1); decide)

/-- Non-degenerate witness on an infinite countable chain with minimum (`ω · p`, `p ≥ 1`)
showing that `IsPumpablePair`, `lem_pump_eq` (Lemma 4.2), and `lem_no_decrement` (Lemma 4.6)
are jointly satisfied on genuine infinite countable chains. -/
theorem witness_pumpable_and_no_decrement :
    ∃ (τ : Fin 2 → MSOType 0 2 0 0),
      τ 0 ∈ countableTypes 0 2 ∧
      τ 1 ∈ hasMinCountableTypes 0 2 (le_refl 2) ∧
      IsPumpablePair (τ 0) (τ 1) ∧
      (∀ (G : ChainMSOFormula 0 (1 + 0) 0),
        ¬ IsBoundedPreimageReparam Set.univ (orderedTypeFormula τ) 0 G) := by
  let M : CountableChain 0 := (CountableChain.singleton (k := 0) Fin.elim0).omegaPow
  obtain ⟨p, hp, hIdem⟩ := exists_idempotent_finPowType (r := 2) M.toChain Fin.elim0
  let W : CountableChain 0 := M.finPow p
  let τW : MSOType 0 2 0 0 := chainSentType 2 W.toChain
  have hIdemW : addSentType τW τW = τW := by
    change addSentType (chainSentType 2 (M.toChain.finPow p))
      (chainSentType 2 (M.toChain.finPow p)) = chainSentType 2 (M.toChain.finPow p)
    rw [chainSentType_finPow]
    exact hIdem
  have hCount : τW ∈ countableTypes 0 2 :=
    (mem_countableTypes_iff τW).mpr ⟨W, rfl⟩
  have hMinW : ∃ w₀ : W.carrier, ∀ z : W.carrier, ¬ z < w₀ := by
    let m₀ : M.carrier := toLex (⟨0, ()⟩ : Σ _ : ℕ, Unit)
    refine ⟨toLex (⟨⟨0, hp⟩, m₀⟩ : Σ _ : Fin p, M.carrier), fun z hz => ?_⟩
    obtain ⟨⟨c, x⟩, rfl⟩ := toLex.surjective z
    rcases sigmaLex_const_lt_iff.mp hz with hc | ⟨_, hx⟩
    · exact Nat.not_lt_zero c.1 hc
    · obtain ⟨⟨n, u⟩, rfl⟩ := toLex.surjective x
      rcases sigmaLex_const_lt_iff.mp hx with hn | ⟨_, hu⟩
      · exact Nat.not_lt_zero n hn
      · exact lt_irrefl () hu
  have hHasMin : τW ∈ hasMinCountableTypes 0 2 (le_refl 2) := by
    rw [mem_hasMinCountableTypes_iff]
    exact ⟨W, hMinW, rfl⟩
  obtain ⟨w₀, _⟩ := hMinW
  have hPump : IsPumpablePair τW τW :=
    isPumpablePair_iff.mpr ⟨W, ⟨w₀⟩, hIdemW, hIdemW, hIdemW⟩
  let τ : Fin 2 → MSOType 0 2 0 0 := fun _ => τW
  have hNoDec := lem_no_decrement (k := 0) (q := 2) (m := 1) (le_refl 2) τ hCount
    (fun _ => hHasMin) (fun _ => hPump)
  exact ⟨τ, hCount, hHasMin, hPump, fun G hG => Nat.not_succ_le_zero 0 (hNoDec.2.1 G hG)⟩

end Papers.arxiv_2605_18248

end
