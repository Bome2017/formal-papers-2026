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

public import Papers.arxiv_2605_18248.Types
import Mathlib.Tactic.Linarith

/-!
# Shelah's Generalized Sum Congruence and Semigroup Structure on MSO Types

This module establishes Shelah's composition theorem for arbitrary linear-order indexed sums
`Chain.sigmaSum` (`chainType_sigmaSum_congr`), together with associativity of `addType` on
realized chains, finite powers `finPowType`, and the finite-semigroup idempotent power theorem.

## Main definitions

- `Papers.arxiv_2605_18248.sigmaLiftSets`: restrict set parameters on `Chain.sigmaSum F` to a
  single summand `F i`.
- `Papers.arxiv_2605_18248.finPowType`: `m`-fold sum `t + ... + t` in `MSOType k r 0 n`.

## Main results

- `Papers.arxiv_2605_18248.chainType_sigmaSum_congr`: Shelah's generalized sum congruence —
  if `F i` and `G i` have the same `r`-type for every `i : ι`, then `Chain.sigmaSum F` and
  `Chain.sigmaSum G` have the same `r`-type.
- `Papers.arxiv_2605_18248.chainSentType_sigmaSum_congr`: sentence-type specialization.
- `Papers.arxiv_2605_18248.chainType_add_assoc`: associativity of `addType` on realized chains.
- `Papers.arxiv_2605_18248.chainType_finPow`: `finPowType` computes the type of `M.finPow m`.
- `Papers.arxiv_2605_18248.exists_idempotent_finPowType`: every realized chain type has a
  positive power `finPowType t p` (`p ≥ 1`) that is idempotent under `addType`.

## References

- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102(3) (1975), 379–419.
- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

universe u

/-! ### Shelah's Generalized Sum Congruence -/

/-- Restrict a family of `n` sets on `Chain.sigmaSum F` to the `i`-th summand `F i`. -/
def sigmaLiftSets {k n : ℕ} {ι : Type u} [LinearOrder ι] (F : ι → Chain.{u} k)
    (V : Fin n → Set (Chain.sigmaSum F).carrier) (i : ι) : Fin n → Set (F i).carrier :=
  fun j => { a : (F i).carrier | toLex (⟨i, a⟩ : Σ idx, (F idx).carrier) ∈ V j }

@[simp]
theorem mem_sigmaLiftSets {k n : ℕ} {ι : Type u} [LinearOrder ι] (F : ι → Chain.{u} k)
    (V : Fin n → Set (Chain.sigmaSum F).carrier) (i : ι) (j : Fin n) (a : (F i).carrier) :
    a ∈ sigmaLiftSets F V i j ↔ toLex (⟨i, a⟩ : Σ idx, (F idx).carrier) ∈ V j := by
  simp [sigmaLiftSets]

/-- Order isomorphism splitting a `Sigma.Lex` sum at a fixed index `i₀ : ι` into
`(< i₀) + (i₀ + (> i₀))`. -/
private noncomputable def sigmaLexSplitIso {ι : Type u} [LinearOrder ι]
    (α : ι → Type u) [∀ i, LinearOrder (α i)] (i₀ : ι) :
    ((Σₗ j : { j : ι // j < i₀ }, α j.1) ⊕ₗ (α i₀ ⊕ₗ Σₗ j : { j : ι // i₀ < j }, α j.1)) ≃o
      Σₗ j : ι, α j := by
  classical
  let toF :
      ((Σₗ j : { j : ι // j < i₀ }, α j.1) ⊕ₗ (α i₀ ⊕ₗ Σₗ j : { j : ι // i₀ < j }, α j.1)) →
      Σₗ j : ι, α j := fun x =>
    match ofLex x with
    | Sum.inl p => toLex ⟨(ofLex p).1.1, (ofLex p).2⟩
    | Sum.inr y =>
      match ofLex y with
      | Sum.inl a => toLex ⟨i₀, a⟩
      | Sum.inr p => toLex ⟨(ofLex p).1.1, (ofLex p).2⟩
  let invF :
      (Σₗ j : ι, α j) →
      ((Σₗ j : { j : ι // j < i₀ }, α j.1) ⊕ₗ (α i₀ ⊕ₗ Σₗ j : { j : ι // i₀ < j }, α j.1)) :=
    fun z =>
      let p := ofLex z
      if hlt : p.1 < i₀ then
        Sum.inlₗ (toLex ⟨⟨p.1, hlt⟩, p.2⟩)
      else if hgt : i₀ < p.1 then
        Sum.inrₗ (Sum.inrₗ (toLex ⟨⟨p.1, hgt⟩, p.2⟩))
      else
        Sum.inrₗ (Sum.inlₗ (cast (congrArg α (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt))) p.2))
  refine
    { toFun := toF
      invFun := invF
      left_inv := by
        intro x
        obtain ⟨p | y, rfl⟩ := toLex.surjective x
        · obtain ⟨⟨⟨j, hj⟩, a⟩, rfl⟩ := toLex.surjective p
          simp [toF, invF, hj, Sum.inlₗ]
        · obtain ⟨a | p, rfl⟩ := toLex.surjective y
          · simp [toF, invF, Sum.inrₗ, Sum.inlₗ]
            rfl
          · obtain ⟨⟨⟨j, hj⟩, a⟩, rfl⟩ := toLex.surjective p
            have hnotlt : ¬ j < i₀ := not_lt.mpr (le_of_lt hj)
            simp [toF, invF, hnotlt, hj, Sum.inrₗ]
      right_inv := by
        intro z
        obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective z
        by_cases hlt : j < i₀
        · simp [toF, invF, hlt, Sum.inlₗ]
        · by_cases hgt : i₀ < j
          · simp [toF, invF, hlt, hgt, Sum.inrₗ]
          · have heq : j = i₀ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst heq
            simp [toF, invF, Sum.inrₗ, Sum.inlₗ]
            rfl
      map_rel_iff' := by
        intro x y
        obtain ⟨px | rx, rfl⟩ := toLex.surjective x
        · obtain ⟨⟨⟨ix, hix⟩, ax⟩, rfl⟩ := toLex.surjective px
          obtain ⟨py | ry, rfl⟩ := toLex.surjective y
          · obtain ⟨⟨⟨iy, hiy⟩, ay⟩, rfl⟩ := toLex.surjective py
            change toLex (⟨ix, ax⟩ : Σ j, α j) ≤ toLex ⟨iy, ay⟩ ↔
              toLex (Sum.inl (toLex (⟨⟨ix, hix⟩, ax⟩ : Σ j : { j // j < i₀ }, α j.1))) ≤
                toLex (Sum.inl (toLex (⟨⟨iy, hiy⟩, ay⟩ : Σ j : { j // j < i₀ }, α j.1)))
            rw [Sum.Lex.inl_le_inl_iff, Sigma.Lex.le_def, Sigma.Lex.le_def]
            constructor
            · rintro (h | ⟨heq, hle⟩)
              · exact Or.inl h
              · have heq' : (⟨ix, hix⟩ : { j : ι // j < i₀ }) = ⟨iy, hiy⟩ := Subtype.ext heq
                cases heq'
                exact Or.inr ⟨rfl, hle⟩
            · rintro (h | ⟨heq, hle⟩)
              · exact Or.inl h
              · cases heq
                exact Or.inr ⟨rfl, hle⟩
          · obtain ⟨ay | py, rfl⟩ := toLex.surjective ry
            · change toLex (⟨ix, ax⟩ : Σ j, α j) ≤ toLex ⟨i₀, ay⟩ ↔
                toLex (Sum.inl _) ≤ toLex (Sum.inr _)
              rw [iff_true_intro (Sum.Lex.inl_le_inr _ _), iff_true, Sigma.Lex.le_def]
              exact Or.inl hix
            · obtain ⟨⟨⟨iy, hiy⟩, ay⟩, rfl⟩ := toLex.surjective py
              change toLex (⟨ix, ax⟩ : Σ j, α j) ≤ toLex ⟨iy, ay⟩ ↔
                toLex (Sum.inl _) ≤ toLex (Sum.inr _)
              rw [iff_true_intro (Sum.Lex.inl_le_inr _ _), iff_true, Sigma.Lex.le_def]
              exact Or.inl (lt_trans hix hiy)
        · obtain ⟨ax | px, rfl⟩ := toLex.surjective rx
          · obtain ⟨py | ry, rfl⟩ := toLex.surjective y
            · obtain ⟨⟨⟨iy, hiy⟩, ay⟩, rfl⟩ := toLex.surjective py
              change toLex (⟨i₀, ax⟩ : Σ j, α j) ≤ toLex ⟨iy, ay⟩ ↔
                toLex (Sum.inr _) ≤ toLex (Sum.inl _)
              rw [iff_false_intro Sum.Lex.not_inr_le_inl, iff_false, Sigma.Lex.le_def]
              rintro (h | ⟨heq, _⟩)
              · exact not_lt_of_gt hiy h
              · exact ne_of_gt hiy heq
            · obtain ⟨ay | py, rfl⟩ := toLex.surjective ry
              · change toLex (⟨i₀, ax⟩ : Σ j, α j) ≤ toLex ⟨i₀, ay⟩ ↔
                  toLex (Sum.inr (toLex (Sum.inl ax))) ≤ toLex (Sum.inr (toLex (Sum.inl ay)))
                rw [Sum.Lex.inr_le_inr_iff, Sum.Lex.inl_le_inl_iff, Sigma.Lex.le_def]
                constructor
                · rintro (h | ⟨_, hle⟩)
                  · exact (lt_irrefl _ h).elim
                  · exact hle
                · intro hle
                  exact Or.inr ⟨rfl, hle⟩
              · obtain ⟨⟨⟨iy, hiy⟩, ay⟩, rfl⟩ := toLex.surjective py
                change toLex (⟨i₀, ax⟩ : Σ j, α j) ≤ toLex ⟨iy, ay⟩ ↔
                  toLex (Sum.inr (toLex (Sum.inl _))) ≤ toLex (Sum.inr (toLex (Sum.inr _)))
                rw [Sum.Lex.inr_le_inr_iff, iff_true_intro (Sum.Lex.inl_le_inr _ _), iff_true,
                  Sigma.Lex.le_def]
                exact Or.inl hiy
          · obtain ⟨⟨⟨ix, hix⟩, ax⟩, rfl⟩ := toLex.surjective px
            obtain ⟨py | ry, rfl⟩ := toLex.surjective y
            · obtain ⟨⟨⟨iy, hiy⟩, ay⟩, rfl⟩ := toLex.surjective py
              change toLex (⟨ix, ax⟩ : Σ j, α j) ≤ toLex ⟨iy, ay⟩ ↔
                toLex (Sum.inr _) ≤ toLex (Sum.inl _)
              rw [iff_false_intro Sum.Lex.not_inr_le_inl, iff_false, Sigma.Lex.le_def]
              have hlt : iy < ix := lt_trans hiy hix
              rintro (h | ⟨heq, _⟩)
              · exact not_lt_of_gt hlt h
              · exact ne_of_gt hlt heq
            · obtain ⟨ay | py, rfl⟩ := toLex.surjective ry
              · change toLex (⟨ix, ax⟩ : Σ j, α j) ≤ toLex ⟨i₀, ay⟩ ↔
                  toLex (Sum.inr (toLex (Sum.inr _))) ≤ toLex (Sum.inr (toLex (Sum.inl _)))
                rw [Sum.Lex.inr_le_inr_iff, iff_false_intro Sum.Lex.not_inr_le_inl, iff_false,
                  Sigma.Lex.le_def]
                rintro (h | ⟨heq, _⟩)
                · exact not_lt_of_gt hix h
                · exact ne_of_gt hix heq
              · obtain ⟨⟨⟨iy, hiy⟩, ay⟩, rfl⟩ := toLex.surjective py
                change toLex (⟨ix, ax⟩ : Σ j, α j) ≤ toLex ⟨iy, ay⟩ ↔
                  toLex (Sum.inr (toLex (Sum.inr
                      (toLex (⟨⟨ix, hix⟩, ax⟩ : Σ j : { j // i₀ < j }, α j.1))))) ≤
                    toLex (Sum.inr (toLex (Sum.inr
                      (toLex (⟨⟨iy, hiy⟩, ay⟩ : Σ j : { j // i₀ < j }, α j.1)))))
                rw [Sum.Lex.inr_le_inr_iff, Sum.Lex.inr_le_inr_iff, Sigma.Lex.le_def,
                  Sigma.Lex.le_def]
                constructor
                · rintro (h | ⟨heq, hle⟩)
                  · exact Or.inl h
                  · have heq' : (⟨ix, hix⟩ : { j : ι // i₀ < j }) = ⟨iy, hiy⟩ := Subtype.ext heq
                    cases heq'
                    exact Or.inr ⟨rfl, hle⟩
                · rintro (h | ⟨heq, hle⟩)
                  · exact Or.inl h
                  · cases heq
                    exact Or.inr ⟨rfl, hle⟩ }

/-- Chain isomorphism splitting `Chain.sigmaSum F` at index `i₀` into
`sigmaSum (j < i₀) + (F i₀ + sigmaSum (i₀ < j))`. -/
private noncomputable def sigmaSumSplitEquiv {k : ℕ} {ι : Type u} [LinearOrder ι]
    (F : ι → Chain.{u} k) (i₀ : ι) :
    ChainEquiv
      ((Chain.sigmaSum (fun j : { j : ι // j < i₀ } => F j.1)).sum
        ((F i₀).sum (Chain.sigmaSum (fun j : { j : ι // i₀ < j } => F j.1))))
      (Chain.sigmaSum F) where
  toOrderIso := sigmaLexSplitIso (fun i => (F i).carrier) i₀
  map_pred p x := by
    obtain ⟨px | rx, rfl⟩ := toLex.surjective x
    · obtain ⟨⟨⟨ix, hix⟩, ax⟩, rfl⟩ := toLex.surjective px
      rfl
    · obtain ⟨ax | px, rfl⟩ := toLex.surjective rx
      · rfl
      · obtain ⟨⟨⟨ix, hix⟩, ax⟩, rfl⟩ := toLex.surjective px
        rfl

private theorem sigmaSumSplitEquiv_inl {k : ℕ} {ι : Type u} [LinearOrder ι]
    (F : ι → Chain.{u} k) (i₀ : ι)
    (p : (Chain.sigmaSum (fun j : { j : ι // j < i₀ } => F j.1)).carrier) :
    (sigmaSumSplitEquiv F i₀).toOrderIso (Sum.inlₗ p) =
      toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ : Σ idx, (F idx).carrier) := by
  classical
  rfl

private theorem sigmaSumSplitEquiv_inr_inl {k : ℕ} {ι : Type u} [LinearOrder ι]
    (F : ι → Chain.{u} k) (i₀ : ι) (a : (F i₀).carrier) :
    (sigmaSumSplitEquiv F i₀).toOrderIso (Sum.inrₗ (Sum.inlₗ a)) =
      toLex (⟨i₀, a⟩ : Σ idx, (F idx).carrier) := by
  classical
  rfl

private theorem sigmaSumSplitEquiv_inr_inr {k : ℕ} {ι : Type u} [LinearOrder ι]
    (F : ι → Chain.{u} k) (i₀ : ι)
    (p : (Chain.sigmaSum (fun j : { j : ι // i₀ < j } => F j.1)).carrier) :
    (sigmaSumSplitEquiv F i₀).toOrderIso (Sum.inrₗ (Sum.inrₗ p)) =
      toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ : Σ idx, (F idx).carrier) := by
  classical
  rfl

/-- Shelah's generalized sum composition theorem: if `F i` and `G i` have the same `r`-type
(under the restricted set assignments) for every `i : ι`, then `Chain.sigmaSum F` and
`Chain.sigmaSum G` have the same `r`-type. -/
theorem chainType_sigmaSum_congr {k : ℕ} :
    ∀ (r : ℕ) {ι : Type u} [LinearOrder ι] (F G : ι → Chain.{u} k) {n : ℕ}
      (VF : Fin n → Set (Chain.sigmaSum F).carrier)
      (VG : Fin n → Set (Chain.sigmaSum G).carrier),
      (∀ i : ι,
        chainType r (F i) Fin.elim0 (sigmaLiftSets F VF i) =
          chainType r (G i) Fin.elim0 (sigmaLiftSets G VG i)) →
      chainType r (Chain.sigmaSum F) Fin.elim0 VF =
        chainType r (Chain.sigmaSum G) Fin.elim0 VG
  | 0, _, _, _, _, _, _, _, _ => @Subsingleton.elim (AtomicType k 0 _) _ _ _
  | r + 1, ι, _, F, G, n, VF, VG, h => by
      have hSub : ∀ (F' G' : ι → Chain.{u} k)
          (VF' : Fin n → Set (Chain.sigmaSum F').carrier)
          (VG' : Fin n → Set (Chain.sigmaSum G').carrier),
          (∀ i : ι,
            chainType (r + 1) (F' i) Fin.elim0 (sigmaLiftSets F' VF' i) =
              chainType (r + 1) (G' i) Fin.elim0 (sigmaLiftSets G' VG' i)) →
          (∀ t ∈ (chainType (r + 1) (Chain.sigmaSum F') Fin.elim0 VF').2.1,
            t ∈ (chainType (r + 1) (Chain.sigmaSum G') Fin.elim0 VG').2.1) ∧
          (∀ t ∈ (chainType (r + 1) (Chain.sigmaSum F') Fin.elim0 VF').2.2,
            t ∈ (chainType (r + 1) (Chain.sigmaSum G') Fin.elim0 VG').2.2) := by
        intro F' G' VF' VG' h'
        constructor
        · -- FO extension
          intro t ht
          rw [mem_chainType_foSet] at ht ⊢
          obtain ⟨x, rfl⟩ := ht
          obtain ⟨⟨i₀, a⟩, rfl⟩ := toLex.surjective x
          have haMem : chainType r (F' i₀) (Fin.snoc Fin.elim0 a) (sigmaLiftSets F' VF' i₀) ∈
              (chainType (r + 1) (G' i₀) Fin.elim0 (sigmaLiftSets G' VG' i₀)).2.1 := by
            rw [← h' i₀, mem_chainType_foSet]
            exact ⟨a, rfl⟩
          rw [mem_chainType_foSet] at haMem
          obtain ⟨b, hb⟩ := haMem
          refine ⟨toLex ⟨i₀, b⟩, ?_⟩
          let eF := sigmaSumSplitEquiv F' i₀
          let eG := sigmaSumSplitEquiv G' i₀
          let FL := Chain.sigmaSum (fun j : { j : ι // j < i₀ } => F' j.1)
          let FR := Chain.sigmaSum (fun j : { j : ι // i₀ < j } => F' j.1)
          let GL := Chain.sigmaSum (fun j : { j : ι // j < i₀ } => G' j.1)
          let GR := Chain.sigmaSum (fun j : { j : ι // i₀ < j } => G' j.1)
          let VFL : Fin n → Set FL.carrier := fun j => { p | eF.toOrderIso (Sum.inlₗ p) ∈ VF' j }
          let VFR : Fin n → Set FR.carrier :=
            fun j => { p | eF.toOrderIso (Sum.inrₗ (Sum.inrₗ p)) ∈ VF' j }
          let VGL : Fin n → Set GL.carrier := fun j => { p | eG.toOrderIso (Sum.inlₗ p) ∈ VG' j }
          let VGR : Fin n → Set GR.carrier :=
            fun j => { p | eG.toOrderIso (Sum.inrₗ (Sum.inrₗ p)) ∈ VG' j }
          have hL : chainType r FL Fin.elim0 VFL = chainType r GL Fin.elim0 VGL := by
            apply chainType_sigmaSum_congr r
            intro ⟨j, hj⟩
            have hproj := congrArg MSOType.proj (h' j)
            rw [chainType_proj, chainType_proj] at hproj
            have hEqF : sigmaLiftSets (fun idx : { idx : ι // idx < i₀ } => F' idx.1) VFL ⟨j, hj⟩ =
                sigmaLiftSets F' VF' j := by
              funext s; ext c
              exact Iff.of_eq (congrArg (· ∈ VF' s)
                (sigmaSumSplitEquiv_inl F' i₀ (toLex ⟨⟨j, hj⟩, c⟩)))
            have hEqG : sigmaLiftSets (fun idx : { idx : ι // idx < i₀ } => G' idx.1) VGL ⟨j, hj⟩ =
                sigmaLiftSets G' VG' j := by
              funext s; ext c
              exact Iff.of_eq (congrArg (· ∈ VG' s)
                (sigmaSumSplitEquiv_inl G' i₀ (toLex ⟨⟨j, hj⟩, c⟩)))
            rw [hEqF, hEqG]
            exact hproj
          have hR : chainType r FR Fin.elim0 VFR = chainType r GR Fin.elim0 VGR := by
            apply chainType_sigmaSum_congr r
            intro ⟨j, hj⟩
            have hproj := congrArg MSOType.proj (h' j)
            rw [chainType_proj, chainType_proj] at hproj
            have hEqF : sigmaLiftSets (fun idx : { idx : ι // i₀ < idx } => F' idx.1) VFR ⟨j, hj⟩ =
                sigmaLiftSets F' VF' j := by
              funext s; ext c
              exact Iff.of_eq (congrArg (· ∈ VF' s)
                (sigmaSumSplitEquiv_inr_inr F' i₀ (toLex ⟨⟨j, hj⟩, c⟩)))
            have hEqG : sigmaLiftSets (fun idx : { idx : ι // i₀ < idx } => G' idx.1) VGR ⟨j, hj⟩ =
                sigmaLiftSets G' VG' j := by
              funext s; ext c
              exact Iff.of_eq (congrArg (· ∈ VG' s)
                (sigmaSumSplitEquiv_inr_inr G' i₀ (toLex ⟨⟨j, hj⟩, c⟩)))
            rw [hEqF, hEqG]
            exact hproj
          have hSplit : ∀ (H : ι → Chain.{u} k) (VH : Fin n → Set (Chain.sigmaSum H).carrier)
              (c : (H i₀).carrier),
              chainType r (Chain.sigmaSum H) (Fin.snoc Fin.elim0 (toLex ⟨i₀, c⟩)) VH =
              addType
                (chainType r (Chain.sigmaSum (fun j : { j : ι // j < i₀ } => H j.1)) Fin.elim0
                  (fun j => { p | (sigmaSumSplitEquiv H i₀).toOrderIso (Sum.inlₗ p) ∈ VH j }))
                (addType
                  (chainType r (H i₀) (Fin.snoc Fin.elim0 c) (sigmaLiftSets H VH i₀))
                  (chainType r (Chain.sigmaSum (fun j : { j : ι // i₀ < j } => H j.1)) Fin.elim0
                    (fun j => { p | (sigmaSumSplitEquiv H i₀).toOrderIso
                      (Sum.inrₗ (Sum.inrₗ p)) ∈ VH j }))) := by
            intro H VH c
            let eH := sigmaSumSplitEquiv H i₀
            let HL := Chain.sigmaSum (fun j : { j : ι // j < i₀ } => H j.1)
            let HR := Chain.sigmaSum (fun j : { j : ι // i₀ < j } => H j.1)
            let VHL : Fin n → Set HL.carrier := fun j => { p | eH.toOrderIso (Sum.inlₗ p) ∈ VH j }
            let VHR : Fin n → Set HR.carrier :=
              fun j => { p | eH.toOrderIso (Sum.inrₗ (Sum.inrₗ p)) ∈ VH j }
            let VHM : Fin n → Set ((H i₀).sum HR).carrier :=
              fun j => Sum.inlₗ '' (sigmaLiftSets H VH i₀ j) ∪ Sum.inrₗ '' (VHR j)
            rw [← chainType_sum r (H i₀) HR (Fin.snoc Fin.elim0 c) Fin.elim0
                  (sigmaLiftSets H VH i₀) VHR,
                ← chainType_sum r HL ((H i₀).sum HR) Fin.elim0
                  (Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c) (Sum.inrₗ ∘ Fin.elim0)) VHL VHM,
                ← chainType_congr eH r]
            congr 1
            · funext i
              have hi0 : i = 0 := Fin.ext (by omega)
              subst hi0
              have h2 : Fin.append (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → HL.carrier))
                  (Sum.inrₗ ∘ Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c)
                    (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → HR.carrier)))
                  (0 : Fin (0 + (1 + 0))) = Sum.inrₗ (Sum.inlₗ c) := by
                have hzero : (0 : Fin (0 + (1 + 0))) = Fin.natAdd 0 (Fin.castAdd 0 (0 : Fin 1)) :=
                  by ext; simp
                have h0 : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
                have hsnoc :
                    Fin.snoc (α := fun _ => (H i₀).carrier) Fin.elim0 c (0 : Fin 1) = c := by
                  rw [h0]
                  exact Fin.snoc_last (α := fun _ => (H i₀).carrier) c Fin.elim0
                rw [hzero, Fin.append_right, Function.comp_apply, Fin.append_left,
                  Function.comp_apply, hsnoc]
              have hLhs : Fin.snoc (α := fun _ => (Chain.sigmaSum H).carrier) Fin.elim0
                  (toLex (⟨i₀, c⟩ : Σ idx, (H idx).carrier)) (0 : Fin 1) =
                  toLex (⟨i₀, c⟩ : Σ idx, (H idx).carrier) := by
                have h0 : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
                rw [h0]
                exact Fin.snoc_last (α := fun _ => (Chain.sigmaSum H).carrier)
                  (toLex (⟨i₀, c⟩ : Σ idx, (H idx).carrier)) Fin.elim0
              have hRhs : eH.toOrderIso
                  (Fin.append (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → HL.carrier))
                    (Sum.inrₗ ∘ Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c)
                      (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → HR.carrier)))
                    (0 : Fin (0 + (1 + 0)))) =
                  toLex (⟨i₀, c⟩ : Σ idx, (H idx).carrier) :=
                (congrArg eH.toOrderIso h2).trans (sigmaSumSplitEquiv_inr_inl H i₀ c)
              exact hLhs.trans hRhs.symm
            · funext j
              ext z
              constructor
              · intro hz
                refine ⟨eH.toOrderIso.symm z, ?_, eH.toOrderIso.apply_symm_apply z⟩
                have hz' : eH.toOrderIso (eH.toOrderIso.symm z) ∈ VH j := by
                  rwa [eH.toOrderIso.apply_symm_apply]
                obtain ⟨p | q, hsym⟩ := toLex.surjective (eH.toOrderIso.symm z)
                · left
                  refine ⟨p, ?_, hsym⟩
                  have hEq : eH.toOrderIso (Sum.inlₗ p) = eH.toOrderIso (eH.toOrderIso.symm z) :=
                    congrArg eH.toOrderIso hsym
                  change eH.toOrderIso (Sum.inlₗ p) ∈ VH j
                  rw [hEq]
                  exact hz'
                · right
                  refine ⟨q, ?_, hsym⟩
                  obtain ⟨a' | p', hq⟩ := toLex.surjective q
                  · left
                    refine ⟨a', ?_, hq⟩
                    have hEq : eH.toOrderIso (Sum.inrₗ (Sum.inlₗ a')) =
                        eH.toOrderIso (eH.toOrderIso.symm z) :=
                      congrArg eH.toOrderIso (by rw [← hsym, ← hq]; rfl)
                    have hmem : toLex (⟨i₀, a'⟩ : Σ idx, (H idx).carrier) ∈ VH j := by
                      rw [← sigmaSumSplitEquiv_inr_inl H i₀ a']
                      exact hEq.symm ▸ hz'
                    exact hmem
                  · right
                    refine ⟨p', ?_, hq⟩
                    have hEq : eH.toOrderIso (Sum.inrₗ (Sum.inrₗ p')) =
                        eH.toOrderIso (eH.toOrderIso.symm z) :=
                      congrArg eH.toOrderIso (by rw [← hsym, ← hq]; rfl)
                    change eH.toOrderIso (Sum.inrₗ (Sum.inrₗ p')) ∈ VH j
                    rw [hEq]
                    exact hz'
              · rintro ⟨w, hw, rfl⟩
                rcases hw with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
                · exact hp
                · rcases hq with ⟨a', ha', rfl⟩ | ⟨p', hp', rfl⟩
                  · rw [sigmaSumSplitEquiv_inr_inl]
                    exact ha'
                  · exact hp'
          rw [hSplit F' VF' a, hSplit G' VG' b, hL, hb, hR]
        · -- SO extension
          intro t ht
          rw [mem_chainType_soSet] at ht ⊢
          obtain ⟨SF, rfl⟩ := ht
          have hChoice : ∀ i : ι, ∃ SGi : Set (G' i).carrier,
              chainType r (G' i) Fin.elim0 (Fin.snoc (sigmaLiftSets G' VG' i) SGi) =
                chainType r (F' i) Fin.elim0
                  (Fin.snoc (sigmaLiftSets F' VF' i)
                    { a : (F' i).carrier | toLex (⟨i, a⟩ : Σ idx, (F' idx).carrier) ∈ SF }) := by
            intro i
            have hmem : chainType r (F' i) Fin.elim0
                (Fin.snoc (sigmaLiftSets F' VF' i)
                  { a : (F' i).carrier | toLex (⟨i, a⟩ : Σ idx, (F' idx).carrier) ∈ SF }) ∈
                (chainType (r + 1) (G' i) Fin.elim0 (sigmaLiftSets G' VG' i)).2.2 := by
              rw [← h' i, mem_chainType_soSet]
              exact ⟨_, rfl⟩
            exact (mem_chainType_soSet _ _ _ _).mp hmem
          choose SGi hSGi using hChoice
          let SG : Set (Chain.sigmaSum G').carrier := { y | (ofLex y).2 ∈ SGi (ofLex y).1 }
          refine ⟨SG, ?_⟩
          apply chainType_sigmaSum_congr r G' F' (Fin.snoc VG' SG) (Fin.snoc VF' SF)
          intro i
          have hF : sigmaLiftSets F' (Fin.snoc VF' SF) i =
              Fin.snoc (sigmaLiftSets F' VF' i)
                { a : (F' i).carrier | toLex (⟨i, a⟩ : Σ idx, (F' idx).carrier) ∈ SF } := by
            funext j
            refine Fin.lastCases ?_ ?_ j <;> simp [sigmaLiftSets]
          have hG : sigmaLiftSets G' (Fin.snoc VG' SG) i =
              Fin.snoc (sigmaLiftSets G' VG' i) (SGi i) := by
            funext j
            refine Fin.lastCases ?_ ?_ j
            · simp only [sigmaLiftSets, Fin.snoc_last, SG]
              rfl
            · intro j₀
              simp [sigmaLiftSets]
          rw [hF, hG, hSGi i]
      have hFG := hSub F G VF VG h
      have hGF := hSub G F VG VF (fun i => (h i).symm)
      refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)
      · exact Finset.Subset.antisymm (fun t ht => hFG.1 t ht) (fun t ht => hGF.1 t ht)
      · exact Finset.Subset.antisymm (fun t ht => hFG.2 t ht) (fun t ht => hGF.2 t ht)

/-- Sentence-type specialization of Shelah's generalized sum congruence. -/
theorem chainSentType_sigmaSum_congr {k : ℕ} (r : ℕ) {ι : Type u} [LinearOrder ι]
    (F G : ι → Chain.{u} k)
    (h : ∀ i : ι, chainSentType r (F i) = chainSentType r (G i)) :
    chainSentType r (Chain.sigmaSum F) = chainSentType r (Chain.sigmaSum G) := by
  apply chainType_sigmaSum_congr r F G Fin.elim0 Fin.elim0
  intro i
  have hF : sigmaLiftSets F Fin.elim0 i = Fin.elim0 := by funext j; exact j.elim0
  have hG : sigmaLiftSets G Fin.elim0 i = Fin.elim0 := by funext j; exact j.elim0
  rw [hF, hG]
  exact h i

/-! ### Associativity, Finite Powers, and Idempotents on Realized Chain Types -/

private def sumAssocLocal {k : ℕ} (A B C : Chain.{u} k) :
    ChainEquiv ((A.sum B).sum C) (A.sum (B.sum C)) where
  toOrderIso := OrderIso.sumLexAssoc A.carrier B.carrier C.carrier
  map_pred p x := by
    obtain ⟨ab | c, rfl⟩ := toLex.surjective x
    · obtain ⟨a | b, rfl⟩ := toLex.surjective ab
      · rfl
      · rfl
    · rfl

private def sumEmptyLocal {k : ℕ} (A : Chain.{0} k) :
    ChainEquiv (A.sum (Chain.empty k)) A where
  toOrderIso := @OrderIso.sumLexEmpty A.carrier (Chain.empty k).carrier _ _
    (inferInstanceAs (IsEmpty Empty))
  map_pred p x := by
    obtain ⟨a | e, rfl⟩ := toLex.surjective x
    · rfl
    · exact e.elim

/-- Associativity of `addType` on `MSOType k r 0 n` for realized chains. -/
theorem chainType_add_assoc {k r n : ℕ} (A B C : Chain.{u} k)
    (VA : Fin n → Set A.carrier) (VB : Fin n → Set B.carrier) (VC : Fin n → Set C.carrier) :
    addType (addType (chainType r A Fin.elim0 VA) (chainType r B Fin.elim0 VB))
        (chainType r C Fin.elim0 VC) =
      addType (chainType r A Fin.elim0 VA)
        (addType (chainType r B Fin.elim0 VB) (chainType r C Fin.elim0 VC)) := by
  let e := sumAssocLocal A B C
  rw [← chainType_sum r A B Fin.elim0 Fin.elim0 VA VB,
      ← chainType_sum r (A.sum B) C _ Fin.elim0 _ VC,
      ← chainType_sum r B C Fin.elim0 Fin.elim0 VB VC,
      ← chainType_sum r A (B.sum C) Fin.elim0 _ VA _,
      ← chainType_congr e r]
  congr 1
  · funext i; exact i.elim0
  · funext j
    ext x
    obtain ⟨a | bc, rfl⟩ := toLex.surjective x
    · constructor
      · rintro ⟨w, hw, hwEq⟩
        obtain ⟨ab | c', rfl⟩ := toLex.surjective w
        · obtain ⟨a' | b', rfl⟩ := toLex.surjective ab
          · rcases hw with ⟨ab', hab', hEq1⟩ | ⟨_, _, hEq1⟩
            · have hEqA : a' = a := Sum.inl.inj (toLex.injective hwEq)
              rcases hEqA with rfl
              have habEq : ab' = Sum.inlₗ a' := Sum.inl.inj (toLex.injective hEq1)
              subst habEq
              rcases hab' with ⟨a'', ha'', hEq2⟩ | ⟨_, _, hEq2⟩
              · have := Sum.inl.inj (toLex.injective hEq2)
                subst this
                exact Or.inl ⟨a'', ha'', rfl⟩
              · cases toLex.injective hEq2
            · cases toLex.injective hEq1
          · cases toLex.injective hwEq
        · cases toLex.injective hwEq
      · rintro (⟨a', ha', hEq⟩ | ⟨_, _, hEq⟩)
        · have heq : a' = a := Sum.inl.inj (toLex.injective hEq)
          subst heq
          exact ⟨Sum.inlₗ (Sum.inlₗ a'), Or.inl ⟨Sum.inlₗ a', Or.inl ⟨a', ha', rfl⟩, rfl⟩, rfl⟩
        · cases toLex.injective hEq
    · obtain ⟨b | c, rfl⟩ := toLex.surjective bc
      · constructor
        · rintro ⟨w, hw, hwEq⟩
          obtain ⟨ab | c', rfl⟩ := toLex.surjective w
          · obtain ⟨a' | b', rfl⟩ := toLex.surjective ab
            · cases toLex.injective hwEq
            · rcases hw with ⟨ab', hab', hEq1⟩ | ⟨_, _, hEq1⟩
              · have hEqB : b' = b :=
                  Sum.inl.inj (toLex.injective (Sum.inr.inj (toLex.injective hwEq)))
                rcases hEqB with rfl
                have habEq : ab' = Sum.inrₗ b' := Sum.inl.inj (toLex.injective hEq1)
                subst habEq
                rcases hab' with ⟨_, _, hEq2⟩ | ⟨b'', hb'', hEq2⟩
                · cases toLex.injective hEq2
                · have := Sum.inr.inj (toLex.injective hEq2)
                  subst this
                  exact Or.inr ⟨Sum.inlₗ b'', Or.inl ⟨b'', hb'', rfl⟩, rfl⟩
              · cases toLex.injective hEq1
          · cases toLex.injective (Sum.inr.inj (toLex.injective hwEq))
        · rintro (⟨_, _, hEq⟩ | ⟨bc', hbc', hEq⟩)
          · cases toLex.injective hEq
          · have hbcEq : bc' = Sum.inlₗ b := Sum.inr.inj (toLex.injective hEq)
            subst hbcEq
            rcases hbc' with ⟨b', hb', hbEq⟩ | ⟨_, _, hbEq⟩
            · have heq : b' = b := Sum.inl.inj (toLex.injective hbEq)
              subst heq
              exact ⟨Sum.inlₗ (Sum.inrₗ b'), Or.inl ⟨Sum.inrₗ b', Or.inr ⟨b', hb', rfl⟩, rfl⟩, rfl⟩
            · cases toLex.injective hbEq
      · constructor
        · rintro ⟨w, hw, hwEq⟩
          obtain ⟨ab | c', rfl⟩ := toLex.surjective w
          · obtain ⟨a' | b', rfl⟩ := toLex.surjective ab
            · cases toLex.injective hwEq
            · cases toLex.injective (Sum.inr.inj (toLex.injective hwEq))
          · rcases hw with ⟨_, _, hEq1⟩ | ⟨c'', hc'', hEq1⟩
            · cases toLex.injective hEq1
            · have hEqC : c' = c :=
                Sum.inr.inj (toLex.injective (Sum.inr.inj (toLex.injective hwEq)))
              subst hEqC
              have := Sum.inr.inj (toLex.injective hEq1)
              subst this
              exact Or.inr ⟨Sum.inrₗ c'', Or.inr ⟨c'', hc'', rfl⟩, rfl⟩
        · rintro (⟨_, _, hEq⟩ | ⟨bc', hbc', hEq⟩)
          · cases toLex.injective hEq
          · have hbcEq : bc' = Sum.inrₗ c := Sum.inr.inj (toLex.injective hEq)
            subst hbcEq
            rcases hbc' with ⟨_, _, hcEq⟩ | ⟨c', hc', hcEq⟩
            · cases toLex.injective hcEq
            · have heq : c' = c := Sum.inr.inj (toLex.injective hcEq)
              subst heq
              exact ⟨Sum.inrₗ c', Or.inr ⟨c', hc', rfl⟩, rfl⟩

/-- `m`-fold sum of `t : MSOType k r 0 n` under `addType`. -/
def finPowType {k r n : ℕ} (t : MSOType k r 0 n) : ℕ → MSOType k r 0 n
  | 0 => emptyType k r n
  | m + 1 => addType (finPowType t m) t

@[simp]
theorem finPowType_zero {k r n : ℕ} (t : MSOType k r 0 n) :
    finPowType t 0 = emptyType k r n := by
  simp [finPowType]

@[simp]
theorem finPowType_succ {k r n : ℕ} (t : MSOType k r 0 n) (m : ℕ) :
    finPowType t (m + 1) = addType (finPowType t m) t := by
  simp [finPowType]

/-- Order isomorphism `((Σₗ _ : Fin m, α) ⊕ₗ α) ≃o Σₗ _ : Fin (m + 1), α`. -/
private def finPowSuccIso {α : Type u} [LinearOrder α] (m : ℕ) :
    ((Σₗ _ : Fin m, α) ⊕ₗ α) ≃o Σₗ _ : Fin (m + 1), α where
  toFun := fun x =>
    match ofLex x with
    | Sum.inl p => toLex ⟨(ofLex p).1.castSucc, (ofLex p).2⟩
    | Sum.inr a => toLex ⟨Fin.last m, a⟩
  invFun := fun p =>
    Fin.lastCases
      (Sum.inrₗ (ofLex p).2)
      (fun i => Sum.inlₗ (toLex ⟨i, (ofLex p).2⟩))
      (ofLex p).1
  left_inv := by
    intro x
    obtain ⟨p | a, rfl⟩ := toLex.surjective x
    · obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective p
      simp [Sum.inlₗ]
    · simp [Sum.inrₗ]
  right_inv := by
    intro p
    obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective p
    refine Fin.lastCases ?_ ?_ i
    · simp [Sum.inrₗ]
    · intro j; simp [Sum.inlₗ]
  map_rel_iff' := by
    intro x y
    obtain ⟨px | ax, rfl⟩ := toLex.surjective x
    · obtain ⟨⟨ix, bx⟩, rfl⟩ := toLex.surjective px
      obtain ⟨py | ay, rfl⟩ := toLex.surjective y
      · obtain ⟨⟨iy, by_⟩, rfl⟩ := toLex.surjective py
        change toLex (⟨ix.castSucc, bx⟩ : Σ _ : Fin (m + 1), α) ≤
            toLex ⟨iy.castSucc, by_⟩ ↔
          toLex (Sum.inl (toLex (⟨ix, bx⟩ : Σ _ : Fin m, α))) ≤
            toLex (Sum.inl (toLex (⟨iy, by_⟩ : Σ _ : Fin m, α)))
        rw [Sum.Lex.inl_le_inl_iff, Sigma.Lex.le_def, Sigma.Lex.le_def]
        constructor
        · rintro (h | ⟨heq, hle⟩)
          · exact Or.inl (Fin.castSucc_lt_castSucc_iff.mp h)
          · have := Fin.castSucc_inj.mp heq
            subst this
            exact Or.inr ⟨rfl, hle⟩
        · rintro (h | ⟨heq, hle⟩)
          · exact Or.inl (Fin.castSucc_lt_castSucc_iff.mpr h)
          · have hxy : ix = iy := heq
            cases hxy
            exact Or.inr ⟨rfl, hle⟩
      · change toLex (⟨ix.castSucc, bx⟩ : Σ _ : Fin (m + 1), α) ≤
            toLex ⟨Fin.last m, ay⟩ ↔
          toLex (Sum.inl _) ≤ toLex (Sum.inr _)
        rw [iff_true_intro (Sum.Lex.inl_le_inr _ _), iff_true, Sigma.Lex.le_def]
        exact Or.inl (Fin.castSucc_lt_last ix)
    · obtain ⟨py | ay, rfl⟩ := toLex.surjective y
      · obtain ⟨⟨iy, by_⟩, rfl⟩ := toLex.surjective py
        change toLex (⟨Fin.last m, ax⟩ : Σ _ : Fin (m + 1), α) ≤
            toLex ⟨iy.castSucc, by_⟩ ↔
          toLex (Sum.inr _) ≤ toLex (Sum.inl _)
        rw [iff_false_intro Sum.Lex.not_inr_le_inl, iff_false, Sigma.Lex.le_def]
        have hlt := Fin.castSucc_lt_last iy
        rintro (h | ⟨heq, _⟩)
        · exact not_lt_of_gt hlt h
        · exact ne_of_gt hlt heq
      · change toLex (⟨Fin.last m, ax⟩ : Σ _ : Fin (m + 1), α) ≤
            toLex ⟨Fin.last m, ay⟩ ↔
          toLex (Sum.inr ax) ≤ toLex (Sum.inr ay)
        rw [Sum.Lex.inr_le_inr_iff, Sigma.Lex.le_def]
        constructor
        · rintro (h | ⟨_, hle⟩)
          · exact (lt_irrefl _ h).elim
          · exact hle
        · intro hle
          exact Or.inr ⟨rfl, hle⟩

/-- `finPowType` of a realized `chainType r M Fin.elim0 V` equals the `r`-type of the `m`-fold
chain sum `M.finPow m` with lifted set parameters. -/
theorem chainType_finPow {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    ∀ m : ℕ,
      chainType r (M.finPow m) Fin.elim0
        (fun j => { p : (M.finPow m).carrier | (ofLex p).2 ∈ V j }) =
      finPowType (chainType r M Fin.elim0 V) m
  | 0 => by
      let e : ChainEquiv (M.finPow 0) (Chain.empty k) :=
        { toOrderIso :=
            { toFun := fun p => (ofLex p).1.elim0
              invFun := fun e => e.elim
              left_inv := fun p => (ofLex p).1.elim0
              right_inv := fun e => e.elim
              map_rel_iff' := fun {p} => (ofLex p).1.elim0 }
          map_pred := fun _ p => (ofLex p).1.elim0 }
      rw [finPowType, ← chainType_empty r n (fun _ => ∅), ← chainType_congr e r]
      congr 1
      funext j; ext a; exact a.elim
  | m + 1 => by
      let e : ChainEquiv ((M.finPow m).sum M) (M.finPow (m + 1)) :=
        { toOrderIso := finPowSuccIso (α := M.carrier) m
          map_pred := fun p x => by
            obtain ⟨px | ax, rfl⟩ := toLex.surjective x
            · obtain ⟨⟨ix, bx⟩, rfl⟩ := toLex.surjective px
              rfl
            · rfl }
      rw [finPowType, ← chainType_finPow M V m,
          ← chainType_sum r (M.finPow m) M Fin.elim0 Fin.elim0 _ V,
          ← chainType_congr e r]
      congr 1
      · funext i; exact i.elim0
      · funext j
        ext p
        obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective p
        refine Fin.lastCases ?_ ?_ i
        · constructor
          · intro ha
            exact ⟨Sum.inrₗ a, Or.inr ⟨a, ha, rfl⟩, rfl⟩
          · rintro ⟨w, hw, hwEq⟩
            rcases hw with ⟨q, _, rfl⟩ | ⟨b, hb, rfl⟩
            · have := congrArg (fun z => (ofLex z).1) hwEq
              exact (ne_of_lt (Fin.castSucc_lt_last _) this).elim
            · have hEq : b = a := congrArg (fun z => (ofLex z).2) hwEq
              change a ∈ V j
              rwa [← hEq]
        · intro idx
          constructor
          · intro ha
            exact ⟨Sum.inlₗ (toLex ⟨idx, a⟩), Or.inl ⟨toLex ⟨idx, a⟩, ha, rfl⟩, rfl⟩
          · rintro ⟨w, hw, hwEq⟩
            rcases hw with ⟨q, hq, rfl⟩ | ⟨b, _, rfl⟩
            · have hEq : (ofLex q).2 = a := congrArg (fun z => (ofLex z).2) hwEq
              change a ∈ V j
              rwa [← hEq]
            · have := congrArg (fun z => (ofLex z).1) hwEq
              exact (ne_of_gt (Fin.castSucc_lt_last _) this).elim

theorem chainSentType_finPow {k r : ℕ} (M : Chain.{0} k) (m : ℕ) :
    chainSentType r (M.finPow m) = finPowType (chainSentType r M) m := by
  have h := chainType_finPow (r := r) M Fin.elim0 m
  have hV : (fun j : Fin 0 =>
      { p : (M.finPow m).carrier | (ofLex p).2 ∈ (Fin.elim0 j : Set M.carrier) }) =
      Fin.elim0 := by funext j; exact j.elim0
  rw [hV] at h
  exact h

/-- `finPowType` is additive on exponents for realized chain types. -/
theorem finPowType_add_realized {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier)
    (a b : ℕ) :
    finPowType (chainType r M Fin.elim0 V) (a + b) =
      addType (finPowType (chainType r M Fin.elim0 V) a)
        (finPowType (chainType r M Fin.elim0 V) b) := by
  induction b with
  | zero =>
    let e := sumEmptyLocal (M.finPow a)
    rw [Nat.add_zero, finPowType, ← chainType_finPow M V a, ← chainType_empty r n (fun _ => ∅),
        ← chainType_sum r (M.finPow a) (Chain.empty k) Fin.elim0 Fin.elim0 _ (fun _ => ∅),
        ← chainType_congr e r]
    congr 1
    · funext i; exact i.elim0
    · funext j
      ext x
      constructor
      · intro hx
        exact ⟨Sum.inlₗ x, Or.inl ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rcases hw with ⟨p, hp, rfl⟩ | ⟨emp, _, rfl⟩
        · exact hp
        · exact emp.elim
  | succ b ih =>
    rw [← Nat.add_assoc, finPowType, finPowType, ih]
    rw [← chainType_finPow M V a, ← chainType_finPow M V b]
    exact chainType_add_assoc (M.finPow a) (M.finPow b) M _ _ V

/-- Finite semigroup idempotent theorem: for every realized chain type
`t = chainType r M Fin.elim0 V`, there exists `p ≥ 1` such that `finPowType t p` is idempotent
under `addType` (realized by `M.finPow p`). -/
theorem exists_idempotent_finPowType {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    ∃ p : ℕ, 1 ≤ p ∧
      addType (finPowType (chainType r M Fin.elim0 V) p)
        (finPowType (chainType r M Fin.elim0 V) p) =
      finPowType (chainType r M Fin.elim0 V) p := by
  let t := chainType r M Fin.elim0 V
  let N := Fintype.card (MSOType k r 0 n)
  let f : Fin (N + 1) → MSOType k r 0 n := fun i => finPowType t (i.1 + 1)
  have hNotInj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  rw [Function.not_injective_iff] at hNotInj
  obtain ⟨i, j, hEq, hNe⟩ := hNotInj
  wlog hij : i < j generalizing i j
  · exact this j i hEq.symm hNe.symm (lt_of_le_of_ne (not_lt.mp hij) hNe.symm)
  let a := i.1 + 1
  let d := j.1 - i.1
  have hdPos : 1 ≤ d := by omega
  have hPeriod : ∀ x : ℕ, a ≤ x → finPowType t (x + d) = finPowType t x := by
    intro x hx
    have hxa : x = (x - a) + a := by omega
    calc finPowType t (x + d)
        = finPowType t ((x - a) + (a + d)) := by congr 1; omega
      _ = addType (finPowType t (x - a)) (finPowType t (a + d)) :=
          finPowType_add_realized M V _ _
      _ = addType (finPowType t (x - a)) (finPowType t a) := by
          have h2 : a + d = j.1 + 1 := by omega
          rw [h2]
          change addType (finPowType t (x - a)) (f j) = addType (finPowType t (x - a)) (f i)
          rw [hEq]
      _ = finPowType t ((x - a) + a) := (finPowType_add_realized M V _ _).symm
      _ = finPowType t x := by rw [← hxa]
  have hPeriodMul : ∀ x m : ℕ, a ≤ x → finPowType t (x + m * d) = finPowType t x := by
    intro x m hx
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : x + (m + 1) * d = (x + m * d) + d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [h1, hPeriod (x + m * d) (by omega), ih]
  refine ⟨a * d, Nat.mul_pos (by omega) hdPos, ?_⟩
  rw [← finPowType_add_realized M V (a * d) (a * d)]
  exact hPeriodMul (a * d) a (Nat.le_mul_of_pos_right a hdPos)

end Papers.arxiv_2605_18248

end
