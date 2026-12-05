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

public import Papers.arxiv_2605_18248.OmegaStarExact
import Mathlib.Tactic.Linarith

/-!
# Soundness of the 4-Bucket Shuffle Closure

This module proves the soundness direction `shuffleStep_so_sound` of the 4-bucket endpoint-flagged
least fixed point `shuffleBuckets`: every type placed in bucket `(false, false)` is realized by a
subset of `Chain.shuffle hm F`.

## Main results

- `Papers.arxiv_2605_18248.shuffleStep_so_sound`: soundness of `shuffleBuckets (rankOps k r)`
  at rank `r + 1` assuming exactness of `omegaType`, `omegaStarType`, and `shuffleType` at rank `r`.

## References

- H. Läuchli and J. Leonard, *On the elementary theory of linear order*, Fundamenta Mathematicae
  59 (1966), 109–116.
- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102(3) (1975), 379–419.
- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Between-Dense Colored Realizations -/

/-- A countable nonempty linear order `ι` with `c : ι → Fin m` realizing `τ` as a between-dense
generalized sum with endpoint flags `p = (hasMin, hasMax)` (allowing a singleton when
`p = (true, true)`). -/
private def Realized4Base {k r m n : ℕ} (F : Fin m → Chain.{0} k)
    (VF : ∀ j : Fin m, Fin n → Set (F j).carrier)
    (p : Bool × Bool) (τ : MSOType k r 0 (n + 1)) : Prop :=
  ∃ (ι : Type) (_ : LinearOrder ι) (_ : Countable ι) (_ : Nonempty ι)
    (c : ι → Fin m),
    (∀ x y : ι, x < y → ∀ j : Fin m, ∃ z : ι, x < z ∧ z < y ∧ c z = j) ∧
    ((∃ a : ι, ∀ x : ι, a ≤ x) ↔ p.1 = true) ∧
    ((∃ b : ι, ∀ x : ι, x ≤ b) ↔ p.2 = true) ∧
    ∃ T : Set (Chain.sigmaSum (fun i : ι => F (c i))).carrier,
      chainType r (Chain.sigmaSum (fun i : ι => F (c i))) Fin.elim0
        (Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (c (ofLex q).1) s }) T) = τ

/-- Non-singleton between-dense colored realization (having `∃ x y : ι, x < y`). -/
private def Realized4 {k r m n : ℕ} (F : Fin m → Chain.{0} k)
    (VF : ∀ j : Fin m, Fin n → Set (F j).carrier)
    (p : Bool × Bool) (τ : MSOType k r 0 (n + 1)) : Prop :=
  ∃ (ι : Type) (_ : LinearOrder ι) (_ : Countable ι) (_ : Nonempty ι)
    (c : ι → Fin m),
    (∃ x y : ι, x < y) ∧
    (∀ x y : ι, x < y → ∀ j : Fin m, ∃ z : ι, x < z ∧ z < y ∧ c z = j) ∧
    ((∃ a : ι, ∀ x : ι, a ≤ x) ↔ p.1 = true) ∧
    ((∃ b : ι, ∀ x : ι, x ≤ b) ↔ p.2 = true) ∧
    ∃ T : Set (Chain.sigmaSum (fun i : ι => F (c i))).carrier,
      chainType r (Chain.sigmaSum (fun i : ι => F (c i))) Fin.elim0
        (Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (c (ofLex q).1) s }) T) = τ

private theorem realized4_to_base {k r m n : ℕ} {F : Fin m → Chain.{0} k}
    {VF : ∀ j : Fin m, Fin n → Set (F j).carrier} {p : Bool × Bool}
    {τ : MSOType k r 0 (n + 1)} (h : Realized4 F VF p τ) : Realized4Base F VF p τ := by
  rcases h with ⟨ι, hLO, hCt, hNe, c, _, hD, hMin, hMax, T, hT⟩
  exact ⟨ι, hLO, hCt, hNe, c, hD, hMin, hMax, T, hT⟩

private theorem realized4Base_of_singleton {k r m n : ℕ} {F : Fin m → Chain.{0} k}
    {VF : ∀ j : Fin m, Fin n → Set (F j).carrier} {s : MSOType k (r + 1) 0 n}
    (hs : s ∈ Finset.univ.image fun j => chainType (r + 1) (F j) Fin.elim0 (VF j))
    {t : MSOType k r 0 (n + 1)} (ht : t ∈ s.2.2) :
    Realized4Base F VF (true, true) t := by
  obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨T₀, rfl⟩ := (mem_chainType_soSet _ _ _ _).mp ht
  refine ⟨Unit, inferInstance, inferInstance, ⟨()⟩, fun _ => j₀, ?_, ?_, ?_,
    { q | (ofLex q).2 ∈ T₀ }, ?_⟩
  · intro x y hxy
    cases x; cases y; exact (lt_irrefl _ hxy).elim
  · exact ⟨fun _ => rfl, fun _ => ⟨(), fun _ => le_refl _⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨(), fun _ => le_refl _⟩⟩
  · refine (chainType_sigmaSum_unique (r := r) (i₀ := ()) (fun _ => rfl)
      (fun _ : Unit => F j₀) _).trans ?_
    congr 1
    funext s
    refine Fin.lastCases ?_ ?_ s
    · ext a
      exact (mem_snoc_last _ _ _).trans (mem_snoc_last (VF j₀) T₀ a).symm
    · intro j₁; ext a
      exact (mem_snoc_castSucc _ _ j₁ _).trans (mem_snoc_castSucc (VF j₀) T₀ j₁ a).symm

/-- Binary-sum closure preserves `Realized4` whenever `!(r1 && l2)`. -/
private theorem realized4_add {k r m n : ℕ} {F : Fin m → Chain.{0} k}
    {VF : ∀ j : Fin m, Fin n → Set (F j).carrier}
    {l r1 l2 rFlag : Bool} (hMid : !(r1 && l2))
    {t₁ t₂ : MSOType k r 0 (n + 1)}
    (h₁ : Realized4Base F VF (l, r1) t₁) (h₂ : Realized4Base F VF (l2, rFlag) t₂) :
    Realized4 F VF (l, rFlag) (addType t₁ t₂) := by
  rcases h₁ with ⟨ι₁, _, _, ⟨a₁⟩, c₁, hD₁, hMin₁, hMax₁, T₁, rfl⟩
  rcases h₂ with ⟨ι₂, _, _, ⟨a₂⟩, c₂, hD₂, hMin₂, hMax₂, T₂, rfl⟩
  let ι := ι₁ ⊕ₗ ι₂
  have hCt : Countable ι :=
    Function.Injective.countable (f := ofLex) toLex.symm.injective
  let c : ι → Fin m := fun x => Sum.elim c₁ c₂ (ofLex x)
  let M₁ := Chain.sigmaSum (fun i : ι₁ => F (c₁ i))
  let M₂ := Chain.sigmaSum (fun i : ι₂ => F (c₂ i))
  let M := Chain.sigmaSum (fun i : ι => F (c i))
  let eSum : ChainEquiv (M₁.sum M₂) M := by
    let g : (M₁.sum M₂).carrier → M.carrier := fun x =>
      Sum.elim
        (fun p : M₁.carrier =>
          (toLex (⟨Sum.inlₗ (ofLex p).1, (ofLex p).2⟩ : Σ i : ι, (F (c i)).carrier) : M.carrier))
        (fun p : M₂.carrier =>
          (toLex (⟨Sum.inrₗ (ofLex p).1, (ofLex p).2⟩ : Σ i : ι, (F (c i)).carrier) : M.carrier))
        (ofLex x)
    have hMono : StrictMono g := by
      intro x y hxy
      obtain ⟨p | p, rfl⟩ := toLex.surjective x <;> obtain ⟨q | q, rfl⟩ := toLex.surjective y
      · obtain ⟨⟨i₁, b₁⟩, rfl⟩ := toLex.surjective p
        obtain ⟨⟨i₂, b₂⟩, rfl⟩ := toLex.surjective q
        have hpq := sigmaLex_toLex_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
        apply sigmaLex_toLex_lt_iff.mpr
        rcases hpq with hlt | ⟨heq, hlt⟩
        · exact Or.inl (Sum.Lex.inl_lt_inl_iff.mpr hlt)
        · subst heq; exact Or.inr ⟨rfl, hlt⟩
      · exact sigmaLex_toLex_lt_iff.mpr (Or.inl (Sum.Lex.inl_lt_inr (ofLex p).1 (ofLex q).1))
      · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr q p))
      · obtain ⟨⟨i₁, b₁⟩, rfl⟩ := toLex.surjective p
        obtain ⟨⟨i₂, b₂⟩, rfl⟩ := toLex.surjective q
        have hpq := sigmaLex_toLex_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
        apply sigmaLex_toLex_lt_iff.mpr
        rcases hpq with hlt | ⟨heq, hlt⟩
        · exact Or.inl (Sum.Lex.inr_lt_inr_iff.mpr hlt)
        · subst heq; exact Or.inr ⟨rfl, hlt⟩
    have hSurj : Function.Surjective g := by
      intro y
      obtain ⟨⟨idx, b⟩, rfl⟩ := toLex.surjective y
      obtain ⟨i₁ | i₂, rfl⟩ := toLex.surjective idx
      · exact ⟨Sum.inlₗ (toLex ⟨i₁, b⟩), rfl⟩
      · exact ⟨Sum.inrₗ (toLex ⟨i₂, b⟩), rfl⟩
    have hPred : ∀ p x, M.pred p (g x) ↔ (M₁.sum M₂).pred p x := by
      intro p x; obtain ⟨q | q, rfl⟩ := toLex.surjective x <;> rfl
    exact chainEquivOfStrictMonoSurj g hMono hSurj hPred
  let T : Set M.carrier := eSum.toOrderIso '' (Sum.inlₗ '' T₁ ∪ Sum.inrₗ '' T₂)
  refine ⟨ι, inferInstance, hCt, ⟨Sum.inlₗ a₁⟩, c,
    ⟨Sum.inlₗ a₁, Sum.inrₗ a₂, Sum.Lex.inl_lt_inr _ _⟩, ?_, ?_, ?_, T, ?_⟩
  · -- Between-dense
    intro x y hxy j
    obtain ⟨x₁ | x₂, rfl⟩ := toLex.surjective x <;> obtain ⟨y₁ | y₂, rfl⟩ := toLex.surjective y
    · obtain ⟨z, hz1, hz2, hcz⟩ := hD₁ x₁ y₁ (Sum.Lex.inl_lt_inl_iff.mp hxy) j
      exact ⟨Sum.inlₗ z, Sum.Lex.inl_lt_inl_iff.mpr hz1, Sum.Lex.inl_lt_inl_iff.mpr hz2, hcz⟩
    · cases r1 with
      | false =>
        have hNoMax : ¬ ∃ b : ι₁, ∀ u : ι₁, u ≤ b := fun h => by
          have := hMax₁.mp h; cases this
        have hGt : ∃ x₁' : ι₁, x₁ < x₁' := by
          by_contra hall
          push Not at hall
          exact hNoMax ⟨x₁, hall⟩
        obtain ⟨x₁', hx₁'⟩ := hGt
        obtain ⟨z, hz1, _, hcz⟩ := hD₁ x₁ x₁' hx₁' j
        exact ⟨Sum.inlₗ z, Sum.Lex.inl_lt_inl_iff.mpr hz1, Sum.Lex.inl_lt_inr _ _, hcz⟩
      | true =>
        cases l2 with
        | true => simp at hMid
        | false =>
          have hNoMin : ¬ ∃ a : ι₂, ∀ u : ι₂, a ≤ u := fun h => by
            have := hMin₂.mp h; cases this
          have hLt : ∃ y₂' : ι₂, y₂' < y₂ := by
            by_contra hall
            push Not at hall
            exact hNoMin ⟨y₂, hall⟩
          obtain ⟨y₂', hy₂'⟩ := hLt
          obtain ⟨z, _, hz2, hcz⟩ := hD₂ y₂' y₂ hy₂' j
          exact ⟨Sum.inrₗ z, Sum.Lex.inl_lt_inr _ _, Sum.Lex.inr_lt_inr_iff.mpr hz2, hcz⟩
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr y₁ x₂))
    · obtain ⟨z, hz1, hz2, hcz⟩ := hD₂ x₂ y₂ (Sum.Lex.inr_lt_inr_iff.mp hxy) j
      exact ⟨Sum.inrₗ z, Sum.Lex.inr_lt_inr_iff.mpr hz1, Sum.Lex.inr_lt_inr_iff.mpr hz2, hcz⟩
  · -- Min flag
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨x₁ | x₂, rfl⟩ := toLex.surjective a
      · exact hMin₁.mp ⟨x₁, fun u => Sum.Lex.inl_le_inl_iff.mp (ha (Sum.inlₗ u))⟩
      · exact absurd (ha (Sum.inlₗ a₁)) Sum.Lex.not_inr_le_inl
    · intro hl
      obtain ⟨x₁, hx₁⟩ := hMin₁.mpr hl
      refine ⟨Sum.inlₗ x₁, fun u => ?_⟩
      obtain ⟨u₁ | u₂, rfl⟩ := toLex.surjective u
      · exact Sum.Lex.inl_le_inl_iff.mpr (hx₁ u₁)
      · exact Sum.Lex.inl_le_inr x₁ u₂
  · -- Max flag
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨x₁ | x₂, rfl⟩ := toLex.surjective b
      · exact absurd (hb (Sum.inrₗ a₂)) Sum.Lex.not_inr_le_inl
      · exact hMax₂.mp ⟨x₂, fun u => Sum.Lex.inr_le_inr_iff.mp (hb (Sum.inrₗ u))⟩
    · intro hr
      obtain ⟨x₂, hx₂⟩ := hMax₂.mpr hr
      refine ⟨Sum.inrₗ x₂, fun u => ?_⟩
      obtain ⟨u₁ | u₂, rfl⟩ := toLex.surjective u
      · exact Sum.Lex.inl_le_inr u₁ x₂
      · exact Sum.Lex.inr_le_inr_iff.mpr (hx₂ u₂)
  · -- Type
    rw [← chainType_sum r M₁ M₂ Fin.elim0 Fin.elim0, ← chainType_congr eSum r]
    congr 1
    · funext i; exact i.elim0
    · funext s
      refine Fin.lastCases ?_ ?_ s
      · ext z
        refine (mem_snoc_last _ T z).trans ?_
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨w, ?_, rfl⟩
          rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · exact Or.inl ⟨p, (mem_snoc_last _ T₁ p).mpr hp, rfl⟩
          · exact Or.inr ⟨p, (mem_snoc_last _ T₂ p).mpr hp, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          refine ⟨w, ?_, rfl⟩
          rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · exact Or.inl ⟨p, (mem_snoc_last _ T₁ p).mp hp, rfl⟩
          · exact Or.inr ⟨p, (mem_snoc_last _ T₂ p).mp hp, rfl⟩
      · intro j₀
        ext z
        refine (mem_snoc_castSucc _ T j₀ z).trans ?_
        obtain ⟨⟨idx, b⟩, rfl⟩ := toLex.surjective z
        obtain ⟨i₁ | i₂, rfl⟩ := toLex.surjective idx
        · constructor
          · intro hb
            exact ⟨Sum.inlₗ (toLex ⟨i₁, b⟩),
              Or.inl ⟨toLex ⟨i₁, b⟩, (mem_snoc_castSucc _ T₁ j₀ _).mpr hb, rfl⟩, rfl⟩
          · rintro ⟨w, hw, hwEq⟩
            obtain ⟨p | p, rfl⟩ := toLex.surjective w
            · rcases hw with ⟨p', hp', hEq⟩ | ⟨_, _, hEq⟩
              · have := Sum.inl.inj (toLex.injective hEq); subst this
                have hIn := (mem_snoc_castSucc _ T₁ j₀ p').mp hp'
                obtain ⟨⟨i₁', b'⟩, rfl⟩ := toLex.surjective p'
                have hSig := Sigma.ext_iff.mp (toLex.injective hwEq)
                have hi : i₁' = i₁ := Sum.inl.inj (toLex.injective hSig.1)
                subst hi
                have hb' : b' = b := eq_of_heq hSig.2
                subst hb'
                exact hIn
              · cases toLex.injective hEq
            · have hSig := Sigma.ext_iff.mp (toLex.injective hwEq)
              cases toLex.injective hSig.1
        · constructor
          · intro hb
            exact ⟨Sum.inrₗ (toLex ⟨i₂, b⟩),
              Or.inr ⟨toLex ⟨i₂, b⟩, (mem_snoc_castSucc _ T₂ j₀ _).mpr hb, rfl⟩, rfl⟩
          · rintro ⟨w, hw, hwEq⟩
            obtain ⟨p | p, rfl⟩ := toLex.surjective w
            · have hSig := Sigma.ext_iff.mp (toLex.injective hwEq)
              cases toLex.injective hSig.1
            · rcases hw with ⟨_, _, hEq⟩ | ⟨p', hp', hEq⟩
              · cases toLex.injective hEq
              · have := Sum.inr.inj (toLex.injective hEq); subst this
                have hIn := (mem_snoc_castSucc _ T₂ j₀ p').mp hp'
                obtain ⟨⟨i₂', b'⟩, rfl⟩ := toLex.surjective p'
                have hSig := Sigma.ext_iff.mp (toLex.injective hwEq)
                have hi : i₂' = i₂ := Sum.inr.inj (toLex.injective hSig.1)
                subst hi
                have hb' : b' = b := eq_of_heq hSig.2
                subst hb'
                exact hIn

/-- `ω`-power closure preserves `Realized4` whenever `!(r1 && l)`. -/
private theorem realized4_omega {k r m n : ℕ} {F : Fin m → Chain.{0} k}
    {VF : ∀ j : Fin m, Fin n → Set (F j).carrier}
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    {l r1 : Bool} (hMid : !(r1 && l)) {t : MSOType k r 0 (n + 1)}
    (ht : Realized4Base F VF (l, r1) t) :
    Realized4 F VF (l, false) (omegaType t) := by
  rcases ht with ⟨ι₀, _, _, ⟨a₀⟩, c₀, hD₀, hMin₀, hMax₀, T₀, rfl⟩
  let ι := Σₗ _ : ℕ, ι₀
  have hCt : Countable ι := Function.Injective.countable (f := ofLex) toLex.symm.injective
  let c : ι → Fin m := fun x => c₀ (ofLex x).2
  let B := Chain.sigmaSum (fun i : ι₀ => F (c₀ i))
  let VB : Fin (n + 1) → Set B.carrier :=
    Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (c₀ (ofLex q).1) s }) T₀
  let T : Set (Chain.sigmaSum (fun x : ι => F (c x))).carrier :=
    { q | toLex (⟨(ofLex (ofLex q).1).2, (ofLex q).2⟩ : Σ i : ι₀, (F (c₀ i)).carrier) ∈ T₀ }
  refine ⟨ι, inferInstance, hCt, ⟨toLex ⟨0, a₀⟩⟩, c,
    ⟨toLex ⟨0, a₀⟩, toLex ⟨1, a₀⟩, sigmaLex_const_lt_iff.mpr (Or.inl Nat.zero_lt_one)⟩,
    ?_, ?_, ?_, T, ?_⟩
  · -- Between-dense
    intro x y hxy j
    obtain ⟨⟨p₁, x₁⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨p₂, x₂⟩, rfl⟩ := toLex.surjective y
    rcases sigmaLex_const_lt_iff.mp hxy with hlt | ⟨heq, hlt⟩
    · cases r1 with
      | false =>
        have hNoMax : ¬ ∃ b : ι₀, ∀ u : ι₀, u ≤ b := fun h => by
          have := hMax₀.mp h; cases this
        have hGt : ∃ x₁' : ι₀, x₁ < x₁' := by
          by_contra hall; push Not at hall; exact hNoMax ⟨x₁, hall⟩
        obtain ⟨x₁', hx₁'⟩ := hGt
        obtain ⟨z, hz1, _, hcz⟩ := hD₀ x₁ x₁' hx₁' j
        exact ⟨toLex ⟨p₁, z⟩, sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hz1⟩),
          sigmaLex_const_lt_iff.mpr (Or.inl hlt), hcz⟩
      | true =>
        cases l with
        | true => simp at hMid
        | false =>
          have hNoMin : ¬ ∃ a : ι₀, ∀ u : ι₀, a ≤ u := fun h => by
            have := hMin₀.mp h; cases this
          have hLt : ∃ x₂' : ι₀, x₂' < x₂ := by
            by_contra hall; push Not at hall; exact hNoMin ⟨x₂, hall⟩
          obtain ⟨x₂', hx₂'⟩ := hLt
          obtain ⟨z, _, hz2, hcz⟩ := hD₀ x₂' x₂ hx₂' j
          exact ⟨toLex ⟨p₂, z⟩, sigmaLex_const_lt_iff.mpr (Or.inl hlt),
            sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hz2⟩), hcz⟩
    · simp only [ofLex_toLex] at heq hlt
      subst heq
      obtain ⟨z, hz1, hz2, hcz⟩ := hD₀ x₁ x₂ hlt j
      exact ⟨toLex ⟨p₁, z⟩, sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hz1⟩),
        sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hz2⟩), hcz⟩
  · -- Min flag
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨⟨p, u⟩, rfl⟩ := toLex.surjective a
      cases p with
      | zero =>
        refine hMin₀.mp ⟨u, fun v => ?_⟩
        have hle := ha (toLex ⟨0, v⟩)
        refine not_lt.mp fun hlt => ?_
        have hltLex : (toLex (⟨0, v⟩ : Σ _ : ℕ, ι₀) : Σₗ _ : ℕ, ι₀) < toLex ⟨0, u⟩ :=
          sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hlt⟩)
        exact not_le_of_gt hltLex hle
      | succ p' =>
        exact absurd (ha (toLex ⟨0, a₀⟩))
          (not_le_of_gt (sigmaLex_const_lt_iff.mpr (Or.inl (Nat.zero_lt_succ p'))))
    · intro hl
      obtain ⟨u, hu⟩ := hMin₀.mpr hl
      refine ⟨toLex ⟨0, u⟩, fun v => ?_⟩
      obtain ⟨⟨p, w⟩, rfl⟩ := toLex.surjective v
      cases p with
      | zero =>
        exact not_lt.mp fun hlt => by
          rcases sigmaLex_const_lt_iff.mp hlt with h1 | ⟨_, h2⟩
          · exact (lt_irrefl 0 h1).elim
          · exact not_le_of_gt h2 (hu w)
      | succ p' => exact le_of_lt (sigmaLex_const_lt_iff.mpr (Or.inl (Nat.zero_lt_succ p')))
  · -- Max flag = false
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨⟨p, u⟩, rfl⟩ := toLex.surjective b
      exact absurd (hb (toLex ⟨p + 1, u⟩))
        (not_le_of_gt (sigmaLex_const_lt_iff.mpr (Or.inl (Nat.lt_succ_self p))))
    · intro h; cases h
  · -- Type via `chainType_sigmaSum_sigma` and `ihOmega`
    rw [← ihOmega B VB]
    refine (chainType_sigmaSum_sigma (r := r) (fun x : ι => F (c x)) _).trans ?_
    congr 1
    funext s
    refine Fin.lastCases ?_ ?_ s
    · ext p
      obtain ⟨⟨idx, q⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective q
      exact (mem_snoc_last _ T _).trans (mem_snoc_last _ T₀ (toLex ⟨i, b⟩)).symm
    · intro j₀; ext p
      obtain ⟨⟨idx, q⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective q
      exact (mem_snoc_castSucc _ T j₀ _).trans
        (mem_snoc_castSucc (fun s => { q | (ofLex q).2 ∈ VF (c₀ (ofLex q).1) s })
          T₀ j₀ (toLex ⟨i, b⟩)).symm

/-- `ω*`-power closure preserves `Realized4` whenever `!(rFlag && l1)`. -/
private theorem realized4_omegaStar {k r m n : ℕ} {F : Fin m → Chain.{0} k}
    {VF : ∀ j : Fin m, Fin n → Set (F j).carrier}
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    {l1 rFlag : Bool} (hMid : !(rFlag && l1)) {t : MSOType k r 0 (n + 1)}
    (ht : Realized4Base F VF (l1, rFlag) t) :
    Realized4 F VF (false, rFlag) (omegaStarType t) := by
  rcases ht with ⟨ι₀, _, _, ⟨a₀⟩, c₀, hD₀, hMin₀, hMax₀, T₀, rfl⟩
  have _ : Countable ℕᵒᵈ :=
    Function.Injective.countable (f := OrderDual.ofDual) fun _ _ h => h
  let ι := Σₗ _ : ℕᵒᵈ, ι₀
  have hCt : Countable ι := Function.Injective.countable (f := ofLex) toLex.symm.injective
  let c : ι → Fin m := fun x => c₀ (ofLex x).2
  let B := Chain.sigmaSum (fun i : ι₀ => F (c₀ i))
  let VB : Fin (n + 1) → Set B.carrier :=
    Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (c₀ (ofLex q).1) s }) T₀
  let T : Set (Chain.sigmaSum (fun x : ι => F (c x))).carrier :=
    { q | toLex (⟨(ofLex (ofLex q).1).2, (ofLex q).2⟩ : Σ i : ι₀, (F (c₀ i)).carrier) ∈ T₀ }
  refine ⟨ι, inferInstance, hCt, ⟨toLex ⟨OrderDual.toDual 0, a₀⟩⟩, c,
    ⟨toLex ⟨OrderDual.toDual 1, a₀⟩, toLex ⟨OrderDual.toDual 0, a₀⟩,
      sigmaLex_const_lt_iff.mpr (Or.inl (show (0 : ℕ) < 1 by omega))⟩,
    ?_, ?_, ?_, T, ?_⟩
  · -- Between-dense
    intro x y hxy j
    obtain ⟨⟨d₁, x₁⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨d₂, x₂⟩, rfl⟩ := toLex.surjective y
    rcases sigmaLex_const_lt_iff.mp hxy with hlt | ⟨heq, hlt⟩
    · cases rFlag with
      | false =>
        have hNoMax : ¬ ∃ b : ι₀, ∀ u : ι₀, u ≤ b := fun h => by
          have := hMax₀.mp h; cases this
        have hGt : ∃ x₁' : ι₀, x₁ < x₁' := by
          by_contra hall; push Not at hall; exact hNoMax ⟨x₁, hall⟩
        obtain ⟨x₁', hx₁'⟩ := hGt
        obtain ⟨z, hz1, _, hcz⟩ := hD₀ x₁ x₁' hx₁' j
        exact ⟨toLex ⟨d₁, z⟩, sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hz1⟩),
          sigmaLex_const_lt_iff.mpr (Or.inl hlt), hcz⟩
      | true =>
        cases l1 with
        | true => simp at hMid
        | false =>
          have hNoMin : ¬ ∃ a : ι₀, ∀ u : ι₀, a ≤ u := fun h => by
            have := hMin₀.mp h; cases this
          have hLt : ∃ x₂' : ι₀, x₂' < x₂ := by
            by_contra hall; push Not at hall; exact hNoMin ⟨x₂, hall⟩
          obtain ⟨x₂', hx₂'⟩ := hLt
          obtain ⟨z, _, hz2, hcz⟩ := hD₀ x₂' x₂ hx₂' j
          exact ⟨toLex ⟨d₂, z⟩, sigmaLex_const_lt_iff.mpr (Or.inl hlt),
            sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hz2⟩), hcz⟩
    · simp only [ofLex_toLex] at heq hlt
      subst heq
      obtain ⟨z, hz1, hz2, hcz⟩ := hD₀ x₁ x₂ hlt j
      exact ⟨toLex ⟨d₁, z⟩, sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hz1⟩),
        sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hz2⟩), hcz⟩
  · -- Min flag = false
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨⟨d, u⟩, rfl⟩ := toLex.surjective a
      exact absurd (ha (toLex ⟨OrderDual.toDual (OrderDual.ofDual d + 1), u⟩))
        (not_le_of_gt (sigmaLex_const_lt_iff.mpr
          (Or.inl (show OrderDual.ofDual d < OrderDual.ofDual d + 1 by omega))))
    · intro h; cases h
  · -- Max flag
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨⟨d, u⟩, rfl⟩ := toLex.surjective b
      let p := OrderDual.ofDual d
      cases hp : p with
      | zero =>
        refine hMax₀.mp ⟨u, fun v => ?_⟩
        have hd : d = OrderDual.toDual 0 := by
          have : OrderDual.ofDual d = 0 := hp
          exact congrArg OrderDual.toDual this
        subst hd
        have hle := hb (toLex ⟨OrderDual.toDual 0, v⟩)
        refine not_lt.mp fun hlt => ?_
        have hltLex : (toLex (⟨OrderDual.toDual 0, u⟩ : Σ _ : ℕᵒᵈ, ι₀) : Σₗ _ : ℕᵒᵈ, ι₀) <
            toLex ⟨OrderDual.toDual 0, v⟩ :=
          sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, hlt⟩)
        exact not_le_of_gt hltLex hle
      | succ p' =>
        have hlt : d < OrderDual.toDual 0 := show (0 : ℕ) < OrderDual.ofDual d by omega
        exact absurd (hb (toLex ⟨OrderDual.toDual 0, a₀⟩))
          (not_le_of_gt (sigmaLex_const_lt_iff.mpr (Or.inl hlt)))
    · intro hr
      obtain ⟨u, hu⟩ := hMax₀.mpr hr
      refine ⟨toLex ⟨OrderDual.toDual 0, u⟩, fun v => ?_⟩
      obtain ⟨⟨d, w⟩, rfl⟩ := toLex.surjective v
      cases hp : OrderDual.ofDual d with
      | zero =>
        have hd : d = OrderDual.toDual 0 := congrArg OrderDual.toDual hp
        subst hd
        exact not_lt.mp fun hlt => by
          rcases sigmaLex_const_lt_iff.mp hlt with h1 | ⟨_, h2⟩
          · exact (lt_irrefl _ h1).elim
          · exact not_le_of_gt h2 (hu w)
      | succ p' =>
        have hlt : d < OrderDual.toDual 0 := show (0 : ℕ) < OrderDual.ofDual d by omega
        exact le_of_lt (sigmaLex_const_lt_iff.mpr (Or.inl hlt))
  · -- Type via `chainType_sigmaSum_sigma` and `ihOmegaStar`
    rw [← ihOmegaStar B VB]
    refine (chainType_sigmaSum_sigma (r := r) (fun x : ι => F (c x)) _).trans ?_
    congr 1
    funext s
    refine Fin.lastCases ?_ ?_ s
    · ext p
      obtain ⟨⟨d, q⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective q
      exact (mem_snoc_last _ T _).trans (mem_snoc_last _ T₀ (toLex ⟨i, b⟩)).symm
    · intro j₀; ext p
      obtain ⟨⟨d, q⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective q
      exact (mem_snoc_castSucc _ T j₀ _).trans
        (mem_snoc_castSucc (fun s => { q | (ofLex q).2 ∈ VF (c₀ (ofLex q).1) s })
          T₀ j₀ (toLex ⟨i, b⟩)).symm

/-- Unified shuffle construction: given a nonempty finite family of between-dense blocks indexed by
`Fin pCard` covering all colors `j : Fin m` and mapping surjectively onto `W`, their dense shuffle
along `ℚ` realizes `shuffleType W` in bucket `(false, false)`. -/
private theorem realized4_shuffle_from_blocks {k r m n pCard wCard : ℕ}
    {F : Fin m → Chain.{0} k} {VF : ∀ j : Fin m, Fin n → Set (F j).carrier}
    (ihShuffle : ∀ {m' n' : ℕ} (hm' : 0 < m') (F' : Fin m' → Chain.{0} k)
      (VF' : ∀ j : Fin m', Fin n' → Set (F' j).carrier),
      chainType r (Chain.shuffle hm' F') Fin.elim0 (liftSetsShuffle hm' F' VF') =
        shuffleType (Finset.univ.image fun j => chainType r (F' j) Fin.elim0 (VF' j)))
    (hpPos : 0 < pCard) (hwPos : 0 < wCard)
    (ιP : Fin pCard → Type) [∀ a, LinearOrder (ιP a)] [∀ a, Countable (ιP a)]
    (aP : ∀ a, ιP a) (cP : ∀ a, ιP a → Fin m)
    (hDP : ∀ a, ∀ x y : ιP a, x < y → ∀ j : Fin m, ∃ z : ιP a, x < z ∧ z < y ∧ cP a z = j)
    (TP : ∀ a, Set (Chain.sigmaSum (fun i : ιP a => F (cP a i))).carrier)
    (typ : Fin pCard → Fin wCard) (hSurjTyp : Function.Surjective typ)
    (Wseq : Fin wCard → MSOType k r 0 (n + 1))
    (hBlockType : ∀ a : Fin pCard,
      chainType r (Chain.sigmaSum (fun i : ιP a => F (cP a i))) Fin.elim0
        (Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (cP a (ofLex q).1) s }) (TP a)) =
        Wseq (typ a))
    (hCovColor : ∀ j : Fin m, ∃ a : Fin pCard, ∃ x : ιP a, cP a x = j) :
    Realized4 F VF (false, false) (shuffleType (Finset.univ.image Wseq)) := by
  have _ : Countable ℚ := countable_rat
  let col : ℚ → Fin pCard := denseRatColor hpPos
  let ι := Σₗ q : ℚ, ιP (col q)
  have hCt : Countable ι := Function.Injective.countable (f := ofLex) toLex.symm.injective
  let c : ι → Fin m := fun x => cP (col (ofLex x).1) (ofLex x).2
  let T : Set (Chain.sigmaSum (fun x : ι => F (c x))).carrier :=
    { z | toLex (⟨(ofLex (ofLex z).1).2, (ofLex z).2⟩ :
        Σ i : ιP (col (ofLex (ofLex z).1).1), (F (cP (col (ofLex (ofLex z).1).1) i)).carrier) ∈
      TP (col (ofLex (ofLex z).1).1) }
  have hRatP := isDenselyColored_iff.mp (isDenselyColored_denseRatColor hpPos)
  refine ⟨ι, inferInstance, hCt, ⟨toLex ⟨0, aP (col 0)⟩⟩, c,
    ⟨toLex ⟨0, aP (col 0)⟩, toLex ⟨1, aP (col 1)⟩, sigmaLex_toLex_lt_iff.mpr (Or.inl zero_lt_one)⟩,
    ?_, ?_, ?_, T, ?_⟩
  · -- Between-dense
    intro x y hxy j
    obtain ⟨⟨q₁, x₁⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨q₂, x₂⟩, rfl⟩ := toLex.surjective y
    rcases sigmaLex_toLex_lt_iff.mp hxy with hlt | ⟨heq, hlt⟩
    · obtain ⟨a, z₀, hcz₀⟩ := hCovColor j
      obtain ⟨q₃, hq13, hq32, hcol3⟩ := hRatP.2.2.2 a q₁ q₂ hlt
      have hcol3' : col q₃ = a := hcol3
      have hzType : ιP a = ιP (col q₃) := by rw [hcol3']
      let z : ιP (col q₃) := cast hzType z₀
      have hcz : cP (col q₃) z = j := by
        have hAux : ∀ (a₁ a₂ : Fin pCard) (h : a₁ = a₂) (u : ιP a₁),
            cP a₂ (cast (congrArg ιP h) u) = cP a₁ u := by
          rintro a₁ _ rfl u; rfl
        exact (hAux a (col q₃) hcol3'.symm z₀).trans hcz₀
      exact ⟨toLex ⟨q₃, z⟩, sigmaLex_toLex_lt_iff.mpr (Or.inl hq13),
        sigmaLex_toLex_lt_iff.mpr (Or.inl hq32), hcz⟩
    · subst heq
      obtain ⟨z, hz1, hz2, hcz⟩ := hDP (col q₁) x₁ x₂ hlt j
      exact ⟨toLex ⟨q₁, z⟩, sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hz1⟩),
        sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hz2⟩), hcz⟩
  · -- Min flag = false
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨⟨q, u⟩, rfl⟩ := toLex.surjective a
      exact absurd (ha (toLex ⟨q - 1, aP (col (q - 1))⟩))
        (not_le_of_gt (sigmaLex_toLex_lt_iff.mpr (Or.inl (by linarith))))
    · intro h; cases h
  · -- Max flag = false
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨⟨q, u⟩, rfl⟩ := toLex.surjective b
      exact absurd (hb (toLex ⟨q + 1, aP (col (q + 1))⟩))
        (not_le_of_gt (sigmaLex_toLex_lt_iff.mpr (Or.inl (by linarith))))
    · intro h; cases h
  · -- Type = `shuffleType (Finset.univ.image Wseq)`
    choose invTyp hInvTyp using hSurjTyp
    let H : Fin wCard → Chain.{0} k := fun idx =>
      Chain.sigmaSum (fun i : ιP (invTyp idx) => F (cP (invTyp idx) i))
    let VH : ∀ idx : Fin wCard, Fin (n + 1) → Set (H idx).carrier := fun idx =>
      Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (cP (invTyp idx) (ofLex q).1) s })
        (TP (invTyp idx))
    have hHType : ∀ idx : Fin wCard, chainType r (H idx) Fin.elim0 (VH idx) = Wseq idx := by
      intro idx
      rw [hBlockType (invTyp idx), hInvTyp idx]
    have hImgEq : Finset.univ.image (fun idx : Fin wCard =>
        chainType r (H idx) Fin.elim0 (VH idx)) = Finset.univ.image Wseq := by
      ext t; simp [hHType]
    rw [← hImgEq, ← ihShuffle hwPos H VH]
    have hDenseTyp : IsDenselyColored (fun q : ℚ => typ (col q)) := by
      rw [isDenselyColored_iff]
      refine ⟨⟨0⟩, inferInstance, inferInstance, ?_⟩
      intro idx a b hab
      obtain ⟨q, haq, hqb, hcq⟩ := hRatP.2.2.2 (invTyp idx) a b hab
      have hcq' : col q = invTyp idx := hcq
      exact ⟨q, haq, hqb, by rw [hcq', hInvTyp idx]⟩
    obtain ⟨eW, heW⟩ := cantor_back_and_forth hDenseTyp (isDenselyColored_denseRatColor hwPos)
    have hColorIso :
        chainType r (Chain.sigmaSum (fun q : ℚ => H (typ (col q)))) Fin.elim0
            (fun s => { p | (ofLex p).2 ∈ VH (typ (col (ofLex p).1)) s }) =
          chainType r (Chain.shuffle hwPos H) Fin.elim0 (liftSetsShuffle hwPos H VH) :=
      chainType_sigmaSum_colorIso eW (fun q => typ (col q)) (denseRatColor hwPos) heW H VH
    rw [← hColorIso]
    let Vfull : Fin (n + 1) → Set (Chain.sigmaSum (fun x : ι => F (c x))).carrier :=
      Fin.snoc (fun s' => { z | (ofLex z).2 ∈ VF (c (ofLex z).1) s' }) T
    refine (chainType_sigmaSum_sigma (r := r) (fun x : ι => F (c x)) Vfull).trans ?_
    apply chainType_sigmaSum_congr
    intro q
    have hL :
        chainType r (Chain.sigmaSum (fun i : ιP (col q) => F (cP (col q) i))) Fin.elim0
          (sigmaLiftSets
            (fun q' : ℚ => Chain.sigmaSum fun i : ιP (col q') => F (cP (col q') i))
            (fun s => { p | toLex (⟨toLex ⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩,
              (ofLex (ofLex p).2).2⟩ : Σ idx : ι, (F (c idx)).carrier) ∈ Vfull s }) q) =
        Wseq (typ (col q)) := by
      rw [← hBlockType (col q)]
      congr 1
      funext s
      refine Fin.lastCases ?_ ?_ s
      · ext z
        rw [mem_sigmaLiftSets]
        exact (mem_snoc_last _ T _).trans (mem_snoc_last _ (TP (col q)) z).symm
      · intro j₀; ext z
        rw [mem_sigmaLiftSets]
        exact (mem_snoc_castSucc _ T j₀ _).trans
          (mem_snoc_castSucc (fun s => { q' | (ofLex q').2 ∈ VF (cP (col q) (ofLex q').1) s })
            (TP (col q)) j₀ z).symm
    have hR :
        chainType r (H (typ (col q))) Fin.elim0
          (sigmaLiftSets (fun q' : ℚ => H (typ (col q')))
            (fun s => { p | (ofLex p).2 ∈ VH (typ (col (ofLex p).1)) s }) q) =
        Wseq (typ (col q)) := by
      rw [← hHType (typ (col q))]
      congr 1
      funext s
      ext z
      rw [mem_sigmaLiftSets]
      rfl
    exact hL.trans hR.symm

/-- Dense-shuffle closure preserves `Realized4` in bucket `(false, false)`. -/
private theorem realized4_shuffle {k r m n : ℕ} (hm : 0 < m)
    {F : Fin m → Chain.{0} k} {VF : ∀ j : Fin m, Fin n → Set (F j).carrier}
    (ihShuffle : ∀ {m' n' : ℕ} (hm' : 0 < m') (F' : Fin m' → Chain.{0} k)
      (VF' : ∀ j : Fin m', Fin n' → Set (F' j).carrier),
      chainType r (Chain.shuffle hm' F') Fin.elim0 (liftSetsShuffle hm' F' VF') =
        shuffleType (Finset.univ.image fun j => chainType r (F' j) Fin.elim0 (VF' j)))
    (W : Finset (MSOType k r 0 (n + 1))) (hWne : W.Nonempty)
    (hWbase : ∀ w ∈ W,
      (∃ s ∈ Finset.univ.image (fun j => chainType (r + 1) (F j) Fin.elim0 (VF j)), w ∈ s.2.2) ∨
      ∃ p : Bool × Bool, Realized4 F VF p w)
    (hWcov : (∃ w ∈ W, ∃ p : Bool × Bool, Realized4 F VF p w) ∨
      ∀ s ∈ Finset.univ.image (fun j => chainType (r + 1) (F j) Fin.elim0 (VF j)),
        ∃ w ∈ W, w ∈ s.2.2) :
    Realized4 F VF (false, false) (shuffleType W) := by
  classical
  let eW : { w // w ∈ W } ≃ Fin W.card := W.equivFin
  have hwPos : 0 < W.card := Finset.card_pos.mpr hWne
  let Wseq : Fin W.card → MSOType k r 0 (n + 1) := fun i => (eW.symm i).1
  have hImgW : Finset.univ.image Wseq = W := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Wseq]
    constructor
    · rintro ⟨i, rfl⟩; exact (eW.symm i).2
    · intro hw; exact ⟨eW ⟨w, hw⟩, by simp⟩
  rw [← hImgW]
  have hBaseAll : ∀ i : Fin W.card, ∃ p : Bool × Bool, Realized4Base F VF p (Wseq i) := by
    intro i
    rcases hWbase (Wseq i) (eW.symm i).2 with ⟨s, hs, hw⟩ | ⟨p, hp⟩
    · exact ⟨(true, true), realized4Base_of_singleton hs hw⟩
    · exact ⟨p, realized4_to_base hp⟩
  rcases hWcov with ⟨w₀, hw₀W, p₀, hR₀⟩ | hAllS
  · -- Case A: some `w₀ ∈ W` has a non-singleton realization containing all colors `j : Fin m`.
    let i₀ : Fin W.card := eW ⟨w₀, hw₀W⟩
    have hChoice : ∀ i : Fin W.card,
        ∃ (ι : Type) (_ : LinearOrder ι) (_ : Countable ι) (a : ι) (c : ι → Fin m),
          (∀ x y : ι, x < y → ∀ j : Fin m, ∃ z : ι, x < z ∧ z < y ∧ c z = j) ∧
          (i = i₀ → ∀ j : Fin m, ∃ z : ι, c z = j) ∧
          ∃ T : Set (Chain.sigmaSum (fun u : ι => F (c u))).carrier,
            chainType r (Chain.sigmaSum (fun u : ι => F (c u))) Fin.elim0
              (Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (c (ofLex q).1) s }) T) = Wseq i := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hEqW : Wseq i₀ = w₀ := by simp [Wseq, i₀]
        rw [hEqW]
        rcases hR₀ with ⟨ι, hLO, hCt, ⟨a⟩, c, ⟨x₀, y₀, hxy₀⟩, hD, _, _, T, hT⟩
        exact ⟨ι, hLO, hCt, a, c, hD, fun _ j => by
          obtain ⟨z, _, _, hcz⟩ := hD x₀ y₀ hxy₀ j; exact ⟨z, hcz⟩, T, hT⟩
      · obtain ⟨_, ι, hLO, hCt, ⟨a⟩, c, hD, _, _, T, hT⟩ := hBaseAll i
        exact ⟨ι, hLO, hCt, a, c, hD, fun h => absurd h hi, T, hT⟩
    choose ιP hLO hCt aP cP hDP hCov0 TP hTP using hChoice
    exact realized4_shuffle_from_blocks ihShuffle hwPos hwPos ιP aP cP hDP TP id
      Function.surjective_id Wseq hTP (fun j => by
        obtain ⟨z, hcz⟩ := hCov0 i₀ rfl j
        exact ⟨i₀, z, hcz⟩)
  · -- Case B: every `j : Fin m` has a singleton witness `w_j ∈ W`.
    have hSing : ∀ j : Fin m, ∃ (i : Fin W.card) (Tj : Set (F j).carrier),
        chainType r (F j) Fin.elim0 (Fin.snoc (VF j) Tj) = Wseq i := by
      intro j
      have hs : chainType (r + 1) (F j) Fin.elim0 (VF j) ∈
          Finset.univ.image (fun j' => chainType (r + 1) (F j') Fin.elim0 (VF j')) :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      obtain ⟨w, hwW, hwMem⟩ := hAllS _ hs
      obtain ⟨Tj, hTj⟩ := (mem_chainType_soSet _ _ _ _).mp hwMem
      refine ⟨eW ⟨w, hwW⟩, Tj, ?_⟩
      simpa [Wseq] using hTj
    choose jIdx jSet hjSet using hSing
    have hBaseChoice : ∀ i : Fin W.card,
        ∃ (ι : Type) (_ : LinearOrder ι) (_ : Countable ι) (a : ι) (c : ι → Fin m),
          (∀ x y : ι, x < y → ∀ j : Fin m, ∃ z : ι, x < z ∧ z < y ∧ c z = j) ∧
          ∃ T : Set (Chain.sigmaSum (fun u : ι => F (c u))).carrier,
            chainType r (Chain.sigmaSum (fun u : ι => F (c u))) Fin.elim0
              (Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (c (ofLex q).1) s }) T) = Wseq i := by
      intro i
      obtain ⟨_, ι, hLO, hCt, ⟨a⟩, c, hD, _, _, T, hT⟩ := hBaseAll i
      exact ⟨ι, hLO, hCt, a, c, hD, T, hT⟩
    choose ιW hLOW hCtW aW cW hDW TW hTW using hBaseChoice
    let pCard := m + W.card
    have hpPos : 0 < pCard := Nat.add_pos_left hm W.card
    let eP : Fin pCard ≃ Fin m ⊕ Fin W.card :=
      { toFun := fun a => if h : a.1 < m then .inl ⟨a.1, h⟩ else .inr ⟨a.1 - m, by omega⟩
        invFun := fun s => match s with
          | .inl j => ⟨j.1, by omega⟩
          | .inr i => ⟨m + i.1, by omega⟩
        left_inv := fun a => by
          by_cases h : a.1 < m
          · simp [h]
          · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
        right_inv := fun s => by
          cases s with
          | inl j => simp [j.2]
          | inr i =>
            have hnot : ¬ (m + i.1 < m) := by omega
            simp only [hnot, ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
    let ιS : Fin m ⊕ Fin W.card → Type := fun s => match s with
      | .inl _ => Unit
      | .inr i => ιW i
    let _ : ∀ s, LinearOrder (ιS s) := fun s => match s with
      | .inl _ => inferInstanceAs (LinearOrder Unit)
      | .inr i => hLOW i
    let _ : ∀ s, Countable (ιS s) := fun s => match s with
      | .inl _ => inferInstanceAs (Countable Unit)
      | .inr i => hCtW i
    let aS : ∀ s, ιS s := fun s => match s with
      | .inl _ => ()
      | .inr i => aW i
    let cS : ∀ s, ιS s → Fin m := fun s => match s with
      | .inl j => fun _ => j
      | .inr i => cW i
    let typS : Fin m ⊕ Fin W.card → Fin W.card := fun s => match s with
      | .inl j => jIdx j
      | .inr i => i
    let TS : ∀ s, Set (Chain.sigmaSum (fun u : ιS s => F (cS s u))).carrier := fun s =>
      match s with
      | .inl j => { q | (ofLex q).2 ∈ jSet j }
      | .inr i => TW i
    have hDS : ∀ s, ∀ x y : ιS s, x < y → ∀ j : Fin m, ∃ z : ιS s, x < z ∧ z < y ∧ cS s z = j := by
      intro s
      cases s with
      | inl j => intro x y hxy; cases x; cases y; exact (lt_irrefl _ hxy).elim
      | inr i => exact hDW i
    have hBlockS : ∀ s : Fin m ⊕ Fin W.card,
        chainType r (Chain.sigmaSum (fun u : ιS s => F (cS s u))) Fin.elim0
          (Fin.snoc (fun t => { q | (ofLex q).2 ∈ VF (cS s (ofLex q).1) t }) (TS s)) =
          Wseq (typS s) := by
      intro s
      cases s with
      | inl j =>
        refine (chainType_sigmaSum_unique (r := r) (i₀ := ()) (fun _ => rfl)
          (fun _ : Unit => F j) _).trans ?_
        refine Eq.trans ?_ (hjSet j)
        congr 1
        funext t
        refine Fin.lastCases ?_ ?_ t
        · ext u
          exact (mem_snoc_last _ _ _).trans (mem_snoc_last (VF j) (jSet j) u).symm
        · intro j₀; ext u
          exact (mem_snoc_castSucc _ _ j₀ _).trans (mem_snoc_castSucc (VF j) (jSet j) j₀ u).symm
      | inr i => exact hTW i
    let ιP : Fin pCard → Type := fun a => ιS (eP a)
    let _ : ∀ a, LinearOrder (ιP a) := fun a => inferInstance
    let _ : ∀ a, Countable (ιP a) := fun a => inferInstance
    let aP : ∀ a, ιP a := fun a => aS (eP a)
    let cP : ∀ a, ιP a → Fin m := fun a => cS (eP a)
    let typ : Fin pCard → Fin W.card := fun a => typS (eP a)
    have hSurjTyp : Function.Surjective typ := by
      intro i
      refine ⟨eP.symm (.inr i), ?_⟩
      simp [typ, typS]
    let TP : ∀ a, Set (Chain.sigmaSum (fun u : ιP a => F (cP a u))).carrier := fun a => TS (eP a)
    have hDP : ∀ a, ∀ x y : ιP a, x < y → ∀ j : Fin m, ∃ z : ιP a, x < z ∧ z < y ∧ cP a z = j :=
      fun a => hDS (eP a)
    have hBlockType : ∀ a : Fin pCard,
        chainType r (Chain.sigmaSum (fun u : ιP a => F (cP a u))) Fin.elim0
          (Fin.snoc (fun s => { q | (ofLex q).2 ∈ VF (cP a (ofLex q).1) s }) (TP a)) =
          Wseq (typ a) :=
      fun a => hBlockS (eP a)
    have hCovColor : ∀ j : Fin m, ∃ a : Fin pCard, ∃ x : ιP a, cP a x = j := by
      intro j
      have hTrans : ∀ (a : Fin pCard) (s : Fin m ⊕ Fin W.card),
          eP a = s → (∃ x : ιS s, cS s x = j) → ∃ x : ιP a, cP a x = j := by
        intro a s hs hx; dsimp only [ιP, cP]; rw [hs]; exact hx
      exact ⟨eP.symm (.inl j), hTrans _ (.inl j) (eP.apply_symm_apply _) ⟨(), rfl⟩⟩
    exact realized4_shuffle_from_blocks ihShuffle hpPos hwPos ιP aP cP hDP TP typ hSurjTyp Wseq
      hBlockType hCovColor

/-- Soundness of `shuffleBuckets (rankOps k r)` at rank `r + 1`: every type in bucket
`(false, false)` belongs to the second-order extension set of `Chain.shuffle hm F`. -/
theorem shuffleStep_so_sound {k r m n : ℕ} (hm : 0 < m)
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    (ihOmegaStar : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaStarPow Fin.elim0 (liftSetsOmegaStar M V) =
        omegaStarType (chainType r M Fin.elim0 V))
    (ihShuffle : ∀ {m' n' : ℕ} (hm' : 0 < m') (F' : Fin m' → Chain.{0} k)
      (VF' : ∀ j : Fin m', Fin n' → Set (F' j).carrier),
      chainType r (Chain.shuffle hm' F') Fin.elim0 (liftSetsShuffle hm' F' VF') =
        shuffleType (Finset.univ.image fun j => chainType r (F' j) Fin.elim0 (VF' j)))
    (F : Fin m → Chain.{0} k) (VF : ∀ j : Fin m, Fin n → Set (F j).carrier)
    {τ : MSOType k r 0 (n + 1)}
    (hτ : τ ∈ shuffleBuckets (rankOps k r)
      (Finset.univ.image fun j => chainType (r + 1) (F j) Fin.elim0 (VF j)) (false, false)) :
    τ ∈ (chainType (r + 1) (Chain.shuffle hm F) Fin.elim0 (liftSetsShuffle hm F VF)).2.2 := by
  let S := Finset.univ.image fun j : Fin m => chainType (r + 1) (F j) Fin.elim0 (VF j)
  have hReal : Realized4 F VF (false, false) τ := by
    refine shuffleBuckets_ind (rankOps k r) S (Realized4 F VF) ?_ ?_ ?_ ?_ (false, false) τ hτ
    · intro l r1 l2 rFlag hMid t₁ t₂ h₁ h₂
      have hb₁ : Realized4Base F VF (l, r1) t₁ := by
        rcases h₁ with ⟨rfl, rfl, s, hs, ht⟩ | hR
        · exact realized4Base_of_singleton hs ht
        · exact realized4_to_base hR
      have hb₂ : Realized4Base F VF (l2, rFlag) t₂ := by
        rcases h₂ with ⟨rfl, rfl, s, hs, ht⟩ | hR
        · exact realized4Base_of_singleton hs ht
        · exact realized4_to_base hR
      exact realized4_add hMid hb₁ hb₂
    · intro l r1 hMid t ht
      have hb : Realized4Base F VF (l, r1) t := by
        rcases ht with ⟨rfl, rfl, s, hs, hmem⟩ | hR
        · exact realized4Base_of_singleton hs hmem
        · exact realized4_to_base hR
      rw [rankOps_omegaOp]
      exact realized4_omega ihOmega hMid hb
    · intro l1 rFlag hMid t ht
      have hb : Realized4Base F VF (l1, rFlag) t := by
        rcases ht with ⟨rfl, rfl, s, hs, hmem⟩ | hR
        · exact realized4Base_of_singleton hs hmem
        · exact realized4_to_base hR
      rw [rankOps_omegaStarOp]
      exact realized4_omegaStar ihOmegaStar hMid hb
    · intro W hWne hWsub hWcov
      rw [rankOps_shuffleOp]
      exact realized4_shuffle hm ihShuffle W hWne hWsub hWcov
  rcases hReal with ⟨ι, _, _, hNe, c, _, hD, hMin, hMax, T, rfl⟩
  have _ : Countable ℚ := countable_rat
  have hDC : IsDenselyColored c := by
    rw [isDenselyColored_iff]
    refine ⟨hNe, ⟨fun x => ?_⟩, ⟨fun x => ?_⟩, fun j a b hab => hD a b hab j⟩
    · by_contra hall
      push Not at hall
      have := hMin.mp ⟨x, hall⟩
      cases this
    · by_contra hall
      push Not at hall
      have := hMax.mp ⟨x, hall⟩
      cases this
  obtain ⟨e, he⟩ := cantor_back_and_forth hDC (isDenselyColored_denseRatColor hm)
  let T' : Set (Chain.shuffle hm F).carrier :=
    { z | toLex (⟨e.symm (ofLex z).1,
        cast (congrArg (fun j => (F j).carrier)
          (by rw [← he (e.symm (ofLex z).1), e.apply_symm_apply])) (ofLex z).2⟩ :
        Σ i : ι, (F (c i)).carrier) ∈ T }
  rw [mem_chainType_soSet]
  refine ⟨T', ?_⟩
  let Vfull : Fin (n + 1) → Set (Chain.sigmaSum (fun q : ℚ => F (denseRatColor hm q))).carrier :=
    Fin.snoc (liftSetsShuffle hm F VF) T'
  refine (chainType_sigmaSum_reindex (r := r) e (fun q => F (denseRatColor hm q)) Vfull).trans ?_
  apply chainType_sigmaSum_congr
  intro i
  have hAux : ∀ (j₁ j₂ : Fin m) (hj : j₁ = j₂)
      (V₁ : Fin (n + 1) → Set (F j₁).carrier) (V₂ : Fin (n + 1) → Set (F j₂).carrier),
      (∀ s, V₁ s = cast (congrArg (fun j => Set (F j).carrier) hj.symm) (V₂ s)) →
      chainType r (F j₁) Fin.elim0 V₁ = chainType r (F j₂) Fin.elim0 V₂ := by
    intro j₁ j₂ hj V₁ V₂ hV
    subst hj; congr 1; funext s; exact hV s
  apply hAux _ _ (he i)
  intro s
  refine Fin.lastCases ?_ ?_ s
  · have hEqSet : ∀ (j₁ j₂ : Fin m) (hj : j₁ = j₂) (q : ℚ) (hq : e i = q)
        (V₁ : Set (F j₁).carrier) (V₂ : Set (F j₂).carrier),
        (∀ a : (F j₁).carrier, a ∈ V₁ ↔ cast (congrArg (fun j => (F j).carrier) hj) a ∈ V₂) →
        V₁ = cast (congrArg (fun j => Set (F j).carrier) hj.symm) V₂ := by
      intro j₁ _ hj _ _ V₁ V₂ hiff
      subst hj
      ext a; exact hiff a
    apply hEqSet _ _ (he i) (e i) rfl
    intro a
    rw [mem_sigmaLiftSets, mem_sigmaLiftSets]
    refine (mem_snoc_last (liftSetsShuffle hm F VF) T' _).trans ?_
    refine Iff.trans ?_ (mem_snoc_last _ T _).symm
    change toLex (⟨e.symm (e i), cast _ a⟩ : Σ u : ι, (F (c u)).carrier) ∈ T ↔
      toLex (⟨i, cast _ a⟩ : Σ u : ι, (F (c u)).carrier) ∈ T
    have hInv : e.symm (e i) = i := e.symm_apply_apply i
    have hEqP : toLex (⟨e.symm (e i),
        cast (congrArg (fun j => (F j).carrier)
          (by rw [← he (e.symm (e i)), e.apply_symm_apply])) a⟩ : Σ u : ι, (F (c u)).carrier) =
        toLex (⟨i, cast (congrArg (fun j => (F j).carrier) (he i)) a⟩ :
          Σ u : ι, (F (c u)).carrier) := by
      apply toLex.injective
      exact Sigma.ext hInv ((cast_heq _ a).trans (cast_heq _ a).symm)
    rw [hEqP]
  · intro j₀
    have h1 : sigmaLiftSets ((fun q : ℚ => F (denseRatColor hm q)) ∘ e)
        (fun s' => { p | toLex (⟨e (ofLex p).1, (ofLex p).2⟩ :
          Σ q, (F (denseRatColor hm q)).carrier) ∈ Vfull s' })
        i j₀.castSucc = VF (denseRatColor hm (e i)) j₀ := by
      ext a
      refine (mem_sigmaLiftSets ((fun q : ℚ => F (denseRatColor hm q)) ∘ e) _ i j₀.castSucc a).trans
        ?_
      exact (mem_snoc_castSucc (liftSetsShuffle hm F VF) T' j₀ _).trans Iff.rfl
    have h2 : sigmaLiftSets (fun u : ι => F (c u))
        (Fin.snoc (fun s' => { q | (ofLex q).2 ∈ VF (c (ofLex q).1) s' }) T) i j₀.castSucc =
        VF (c i) j₀ := by
      ext a
      refine (mem_sigmaLiftSets (fun u : ι => F (c u)) _ i j₀.castSucc a).trans ?_
      exact (mem_snoc_castSucc _ T j₀ _).trans Iff.rfl
    refine h1.trans ?_
    refine Eq.trans ?_
      (congrArg (cast (congrArg (fun j => Set (F j).carrier) (he i).symm)) h2.symm)
    have hVF : ∀ (j₁ j₂ : Fin m) (hj : j₁ = j₂),
        VF j₁ j₀ = cast (congrArg (fun j => Set (F j).carrier) hj.symm) (VF j₂ j₀) := by
      rintro j₁ _ rfl; rfl
    exact hVF _ _ (he i)

end Papers.arxiv_2605_18248

end
