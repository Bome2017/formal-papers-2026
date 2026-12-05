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

public import Papers.arxiv_2605_18248.NoDecrement
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Reparameterization Combinators (Proposition 4.8 and Lemma 4.9)

This module formalizes the minimal-reparameterization definitions, Proposition 4.8
(`prop:same-min`), Lemma 4.9 (`lem:disj-max`), and the arity-zero Case-1 counterexamples for
Lemma 4.9 and Theorem 4.1 of Alexander Rabinovich, "Decidability of MSO Reparameterization over
Countable Chains" (`arXiv:2605.18248`).

## Main definitions

- `Papers.arxiv_2605_18248.projImageFormula`: image projection `∃ x̄, G(x̄, ȳ)`.
- `Papers.arxiv_2605_18248.IsMinimalReparameterization`, `minReparamDim`: minimal
  reparameterization predicate and minimal reparameterization dimension.
- `Papers.arxiv_2605_18248.reparamToProj`, `reparamFromProj`: computable translations between
  reparameterizations of `φ` and of `∃ x̄, G(x̄, ȳ)` (Proposition 4.8).
- `Papers.arxiv_2605_18248.padCoordReparam`, `disjMaxDim`, `disjReparamFormula`: computable
  padding and disjunction reparameterization (Lemma 4.9).

## Main results

- `Papers.arxiv_2605_18248.prop_same_min`: Proposition 4.8 (`prop:same-min`).
- `Papers.arxiv_2605_18248.lem_disj_max`: Lemma 4.9 (`lem:disj-max`) for `n ≥ 1`.
- `Papers.arxiv_2605_18248.lem_disj_max_literal_counterexample`: Case-1 counterexample for
  Lemma 4.9 at `n = 0`.
- `Papers.arxiv_2605_18248.thm_m_dim_reparam_zero_arity_counterexample`: Case-1 counterexample
  showing exact `m`-dimensional functional reparameterization fails at `n = 0, m ≥ 1`.

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Projection Formula and Minimal Reparameterization -/

/-- The image projection formula `∃ x̄, G(x̄, ȳ)` with `d` free first-order variables. -/
def projImageFormula {k m d : ℕ} (G : ChainMSOFormula k (m + d) 0) : ChainMSOFormula k d 0 :=
  ChainMSOFormula.exBlock m
    (ChainMSOFormula.reindex (Fin.addCases (Fin.natAdd d) (Fin.castAdd m)) Fin.elim0 G)

theorem realize_projImageFormula {k m d : ℕ} {M : Chain.{0} k}
    (G : ChainMSOFormula k (m + d) 0) (b : Fin d → M.carrier) :
    (projImageFormula G).Realize M b Fin.elim0 ↔
      ∃ a : Fin m → M.carrier, G.Realize M (Fin.append a b) Fin.elim0 := by
  rw [projImageFormula, ChainMSOFormula.realize_exBlock]
  refine exists_congr fun a => ?_
  rw [ChainMSOFormula.realize_reindex]
  have h1 : Fin.append b a ∘ Fin.addCases (Fin.natAdd d) (Fin.castAdd m) = Fin.append a b := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext j; exact j.elim0
  rw [h1, h2]

/-- A functional `d`-dimensional reparameterization `G` of `φ` over `C` is minimal if every
bounded-preimage reparameterization of `φ` over `C` has dimension at least `d`
(`main.tex:953-958`). -/
@[expose]
def IsMinimalReparameterization {k m : ℕ} (C : Set (CountableChain k))
    (φ : ChainMSOFormula k m 0) (d : ℕ) (G : ChainMSOFormula k (m + d) 0) : Prop :=
  IsReparameterization C φ d G ∧
    ∀ (d' : ℕ) (G' : ChainMSOFormula k (m + d') 0),
      IsBoundedPreimageReparam C φ d' G' → d ≤ d'

/-- The minimal reparameterization dimension of `φ` over `C`. -/
@[expose]
noncomputable def minReparamDim {k m : ℕ} (C : Set (CountableChain k))
    (φ : ChainMSOFormula k m 0) : ℕ :=
  sInf { d : ℕ | ∃ G : ChainMSOFormula k (m + d) 0, IsBoundedPreimageReparam C φ d G }

theorem minReparamDim_eq_of_isMinimal {k m d : ℕ} {C : Set (CountableChain k)}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    (h : IsMinimalReparameterization C φ d G) :
    minReparamDim C φ = d := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨G, h.1.toIsBoundedPreimageReparam⟩
  · refine le_csInf (s := { d' : ℕ | ∃ G' : ChainMSOFormula k (m + d') 0,
        IsBoundedPreimageReparam C φ d' G' }) ⟨d, G, h.1.toIsBoundedPreimageReparam⟩ ?_
    rintro d' ⟨G', hG'⟩
    exact h.2 d' G' hG'

/-! ### Reduction Between `chainClassOf ψ` and `Set.univ` (`main.tex:726-729`) -/

theorem realize_sentReindex {k m : ℕ} {M : CountableChain k}
    (ψ : ChainMSOSentence k) (v : Fin m → M.carrier) :
    (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ).Realize M.toChain v Fin.elim0 ↔
      M ∈ chainClassOf ψ := by
  rw [ChainMSOFormula.realize_reindex]
  have h1 : v ∘ Fin.elim0 = Fin.elim0 := by funext i; exact i.elim0
  have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext i; exact i.elim0
  rw [h1, h2]
  rfl

theorem isBoundedPreimageReparam_classOf_iff {k m d : ℕ} (ψ : ChainMSOSentence k)
    (φ : ChainMSOFormula k m 0) (G : ChainMSOFormula k (m + d) 0) :
    IsBoundedPreimageReparam (chainClassOf ψ) φ d G ↔
      IsBoundedPreimageReparam Set.univ
        (φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)) d
        (G.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro M _ a
      simp only [ChainMSOFormula.realize_and, realize_sentReindex]
      constructor
      · rintro ⟨hφ, hM⟩
        obtain ⟨b, hb⟩ := (h.same_domain M hM a).mp hφ
        exact ⟨b, hb, hM⟩
      · rintro ⟨b, hb, hM⟩
        exact ⟨(h.same_domain M hM a).mpr ⟨b, hb⟩, hM⟩
    · obtain ⟨N, hN⟩ := h.bounded_preimage
      refine ⟨N, fun M _ b => ?_⟩
      by_cases hM : M ∈ chainClassOf ψ
      · have hset : { a : Fin m → M.carrier |
            (G.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)).Realize
              M.toChain (Fin.append a b) Fin.elim0 } =
            { a : Fin m → M.carrier | G.Realize M.toChain (Fin.append a b) Fin.elim0 } := by
          ext a; simp [ChainMSOFormula.realize_and, realize_sentReindex, hM]
        rw [hset]; exact hN M hM b
      · have hset : { a : Fin m → M.carrier |
            (G.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)).Realize
              M.toChain (Fin.append a b) Fin.elim0 } = ∅ := by
          ext a; simp [ChainMSOFormula.realize_and, realize_sentReindex, hM]
        rw [hset]; simp
  · intro h
    refine ⟨?_, ?_⟩
    · intro M hM a
      have hs := h.same_domain M (Set.mem_univ M) a
      simp only [ChainMSOFormula.realize_and, realize_sentReindex, hM, and_true] at hs
      exact hs
    · obtain ⟨N, hN⟩ := h.bounded_preimage
      refine ⟨N, fun M hM b => ?_⟩
      have hb := hN M (Set.mem_univ M) b
      have hset : { a : Fin m → M.carrier |
          (G.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)).Realize
            M.toChain (Fin.append a b) Fin.elim0 } =
          { a : Fin m → M.carrier | G.Realize M.toChain (Fin.append a b) Fin.elim0 } := by
        ext a; simp [ChainMSOFormula.realize_and, realize_sentReindex, hM]
      rwa [hset] at hb

theorem isCoordReparam_of_univ_and_sent {k m d : ℕ} (ψ : ChainMSOSentence k)
    (φ : ChainMSOFormula k m 0) (G : ChainMSOFormula k (m + d) 0)
    (h : IsCoordReparameterization Set.univ
      (φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)) d G) :
    IsCoordReparameterization (chainClassOf ψ) φ d G := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro M hM a
    have hs := h.1.same_domain M (Set.mem_univ M) a
    simp only [ChainMSOFormula.realize_and, realize_sentReindex, hM, and_true] at hs
    exact hs
  · obtain ⟨N, hN⟩ := h.1.bounded_preimage
    exact ⟨N, fun M _ b => hN M (Set.mem_univ M) b⟩
  · intro M _ a b₁ b₂ h₁ h₂
    exact h.1.functional M (Set.mem_univ M) a b₁ b₂ h₁ h₂
  · intro M _ a b hab
    exact h.2 M (Set.mem_univ M) a b hab

/-! ### Proposition 4.8 (`prop:same-min`) -/

/-- Computable translation from an `l`-dimensional reparameterization `F(x̄, ū)` of `φ(x̄)` to
an `l`-dimensional reparameterization of `∃ x̄, G(x̄, ȳ)` by selecting the lexicographically
minimal preimage `x̄` of `ȳ` under `G` (`prop:same-min`). -/
def reparamToProj {k m d l : ℕ} (G : ChainMSOFormula k (m + d) 0)
    (F : ChainMSOFormula k (m + l) 0) : ChainMSOFormula k (d + l) 0 :=
  let G_xy : ChainMSOFormula k ((d + l) + m) 0 :=
    ChainMSOFormula.reindex
      (Fin.addCases (Fin.natAdd (d + l)) (fun j => Fin.castAdd m (Fin.castAdd l j))) Fin.elim0 G
  let F_xu : ChainMSOFormula k ((d + l) + m) 0 :=
    ChainMSOFormula.reindex
      (Fin.addCases (Fin.natAdd (d + l)) (fun j => Fin.castAdd m (Fin.natAdd d j))) Fin.elim0 F
  let G_x'y : ChainMSOFormula k (((d + l) + m) + m) 0 :=
    ChainMSOFormula.reindex
      (Fin.addCases (Fin.natAdd ((d + l) + m))
        (fun j => Fin.castAdd m (Fin.castAdd m (Fin.castAdd l j))))
      Fin.elim0 G
  let xLeX' : ChainMSOFormula k (((d + l) + m) + m) 0 :=
    ChainMSOFormula.reindex
      (Fin.addCases (fun i => Fin.castAdd m (Fin.natAdd (d + l) i))
        (fun i => Fin.natAdd ((d + l) + m) i))
      Fin.elim0 (ChainMSOFormula.lexLe m)
  ChainMSOFormula.exBlock m
    (F_xu.and (G_xy.and (ChainMSOFormula.allBlock m (G_x'y.imp xLeX'))))

theorem realize_reparamToProj {k m d l : ℕ} {M : Chain.{0} k}
    (G : ChainMSOFormula k (m + d) 0) (F : ChainMSOFormula k (m + l) 0)
    (b : Fin d → M.carrier) (u : Fin l → M.carrier) :
    (reparamToProj G F).Realize M (Fin.append b u) Fin.elim0 ↔
      ∃ a : Fin m → M.carrier,
        F.Realize M (Fin.append a u) Fin.elim0 ∧
        G.Realize M (Fin.append a b) Fin.elim0 ∧
        ∀ a' : Fin m → M.carrier, G.Realize M (Fin.append a' b) Fin.elim0 →
          toLex a ≤ toLex a' := by
  rw [reparamToProj, ChainMSOFormula.realize_exBlock]
  refine exists_congr fun a => ?_
  rw [ChainMSOFormula.realize_and, ChainMSOFormula.realize_and, ChainMSOFormula.realize_allBlock]
  have hE0 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext j; exact j.elim0
  have hF : Fin.append (Fin.append b u) a ∘
      Fin.addCases (Fin.natAdd (d + l)) (fun j => Fin.castAdd m (Fin.natAdd d j)) =
      Fin.append a u := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  have hG : Fin.append (Fin.append b u) a ∘
      Fin.addCases (Fin.natAdd (d + l)) (fun j => Fin.castAdd m (Fin.castAdd l j)) =
      Fin.append a b := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  rw [ChainMSOFormula.realize_reindex, ChainMSOFormula.realize_reindex, hF, hG, hE0]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a' => ?_))
  rw [ChainMSOFormula.realize_imp, ChainMSOFormula.realize_reindex, ChainMSOFormula.realize_reindex]
  have hG' : Fin.append (Fin.append (Fin.append b u) a) a' ∘
      Fin.addCases (Fin.natAdd ((d + l) + m))
        (fun j => Fin.castAdd m (Fin.castAdd m (Fin.castAdd l j))) =
      Fin.append a' b := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  have hLex : Fin.append (Fin.append (Fin.append b u) a) a' ∘
      Fin.addCases (fun i => Fin.castAdd m (Fin.natAdd (d + l) i))
        (fun i => Fin.natAdd ((d + l) + m) i) =
      Fin.append a a' := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Function.comp_apply, Fin.addCases_left, Fin.append_left, Fin.append_right,
        Fin.append_left]
    · intro j
      rw [Function.comp_apply, Fin.addCases_right, Fin.append_right, Fin.append_right]
  rw [hG', hLex, hE0, ChainMSOFormula.realize_lexLe]

/-- Computable translation from an `l`-dimensional reparameterization `H(ȳ, ū)` of
`∃ x̄, G(x̄, ȳ)` to an `l`-dimensional reparameterization of `φ(x̄)` by composition
`∃ ȳ, G(x̄, ȳ) ∧ H(ȳ, ū)` (`prop:same-min`). -/
def reparamFromProj {k m d l : ℕ} (G : ChainMSOFormula k (m + d) 0)
    (H : ChainMSOFormula k (d + l) 0) : ChainMSOFormula k (m + l) 0 :=
  let G_xy : ChainMSOFormula k ((m + l) + d) 0 :=
    ChainMSOFormula.reindex
      (Fin.addCases (fun i => Fin.castAdd d (Fin.castAdd l i)) (Fin.natAdd (m + l))) Fin.elim0 G
  let H_yu : ChainMSOFormula k ((m + l) + d) 0 :=
    ChainMSOFormula.reindex
      (Fin.addCases (Fin.natAdd (m + l)) (fun j => Fin.castAdd d (Fin.natAdd m j))) Fin.elim0 H
  ChainMSOFormula.exBlock d (G_xy.and H_yu)

theorem realize_reparamFromProj {k m d l : ℕ} {M : Chain.{0} k}
    (G : ChainMSOFormula k (m + d) 0) (H : ChainMSOFormula k (d + l) 0)
    (a : Fin m → M.carrier) (u : Fin l → M.carrier) :
    (reparamFromProj G H).Realize M (Fin.append a u) Fin.elim0 ↔
      ∃ b : Fin d → M.carrier,
        G.Realize M (Fin.append a b) Fin.elim0 ∧
        H.Realize M (Fin.append b u) Fin.elim0 := by
  rw [reparamFromProj, ChainMSOFormula.realize_exBlock]
  refine exists_congr fun b => ?_
  rw [ChainMSOFormula.realize_and, ChainMSOFormula.realize_reindex, ChainMSOFormula.realize_reindex]
  have hE0 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext j; exact j.elim0
  have hG : Fin.append (Fin.append a u) b ∘
      Fin.addCases (fun i => Fin.castAdd d (Fin.castAdd l i)) (Fin.natAdd (m + l)) =
      Fin.append a b := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Function.comp_apply, Fin.addCases_left, Fin.append_left, Fin.append_left, Fin.append_left]
    · intro j
      rw [Function.comp_apply, Fin.addCases_right, Fin.append_right, Fin.append_right]
  have hH : Fin.append (Fin.append a u) b ∘
      Fin.addCases (Fin.natAdd (m + l)) (fun j => Fin.castAdd d (Fin.natAdd m j)) =
      Fin.append b u := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Function.comp_apply, Fin.addCases_left, Fin.append_right, Fin.append_left]
    · intro j
      rw [Function.comp_apply, Fin.addCases_right, Fin.append_left, Fin.append_right,
        Fin.append_right]
  rw [hG, hH, hE0]

private theorem exists_lexMin_of_encard_le {α : Type*} [LinearOrder α] {m N : ℕ}
    {S : Set (Fin m → α)} (hNe : S.Nonempty) (hCard : S.encard ≤ N) :
    ∃ a ∈ S, ∀ a' ∈ S, toLex a ≤ toLex a' := by
  classical
  have hFin : S.Finite := Set.finite_of_encard_le_coe hCard
  let T : Finset (Lex (Fin m → α)) := hFin.toFinset.image toLex
  have hTNe : T.Nonempty := by
    obtain ⟨a, ha⟩ := hNe
    exact ⟨toLex a, Finset.mem_image.mpr ⟨a, hFin.mem_toFinset.mpr ha, rfl⟩⟩
  let m0 := T.min' hTNe
  have hm0 : m0 ∈ T := Finset.min'_mem T hTNe
  obtain ⟨a, haT, haEq⟩ := Finset.mem_image.mp hm0
  refine ⟨a, hFin.mem_toFinset.mp haT, fun a' ha' => ?_⟩
  rw [haEq]
  exact Finset.min'_le T (toLex a') (Finset.mem_image.mpr ⟨a', hFin.mem_toFinset.mpr ha', rfl⟩)

theorem encard_le_of_inj_into {α β : Type*} {A : Set α} {B : Set β}
    (f : ∀ a, a ∈ A → β) (hfMem : ∀ a (ha : a ∈ A), f a ha ∈ B)
    (hfInj : ∀ a₁ ha₁ a₂ ha₂, f a₁ ha₁ = f a₂ ha₂ → a₁ = a₂) :
    A.encard ≤ B.encard := by
  have hSub : Set.range (fun x : A => f x.1 x.2) ⊆ B := by
    rintro _ ⟨⟨a, ha⟩, rfl⟩; exact hfMem a ha
  have hInj : Function.Injective (fun x : A => f x.1 x.2) := by
    rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hEq
    exact Subtype.ext (hfInj a₁ ha₁ a₂ ha₂ hEq)
  calc A.encard = ENat.card A := (ENat.card_coe_set_eq A).symm
    _ = (Set.range (fun x : A => f x.1 x.2)).encard := by
        rw [← Set.encard_univ, ← Set.image_univ]
        exact (hInj.injOn.encard_image).symm
    _ ≤ B.encard := Set.encard_le_encard hSub

private theorem encard_biUnion_fin_bound {α β : Type*} {B : Set β} {R : β → Set α} {N₁ N₂ : ℕ}
    (hB : B.encard ≤ N₁) (hR : ∀ b ∈ B, (R b).encard ≤ N₂) :
    (⋃ b ∈ B, R b).encard ≤ (N₁ * N₂ : ℕ) := by
  classical
  have hFinB : B.Finite := Set.finite_of_encard_le_coe hB
  have hFinR : ∀ b ∈ B, (R b).Finite := fun b hb => Set.finite_of_encard_le_coe (hR b hb)
  let F : Finset α := hFinB.toFinset.biUnion fun b =>
    if hb : b ∈ B then (hFinR b hb).toFinset else ∅
  have hEq : (⋃ b ∈ B, R b) = (F : Set α) := by
    ext a
    simp only [Set.mem_iUnion, Finset.mem_coe, F, Finset.mem_biUnion, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨b, hb, ha⟩
      exact ⟨b, hb, by simp [hb, ha]⟩
    · rintro ⟨b, hb, ha⟩
      simp only [hb, ↓reduceDIte, Set.Finite.mem_toFinset] at ha
      exact ⟨b, hb, ha⟩
  rw [hEq, Set.encard_coe_eq_coe_finsetCard]
  have hBCard : hFinB.toFinset.card ≤ N₁ := by
    have : (hFinB.toFinset.card : ℕ∞) ≤ N₁ := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]; exact hB
    exact Nat.cast_le.mp this
  have hRCard : ∀ b ∈ hFinB.toFinset,
      (if hb : b ∈ B then (hFinR b hb).toFinset else ∅).card ≤ N₂ := by
    intro b hb
    have hb' : b ∈ B := hFinB.mem_toFinset.mp hb
    simp only [hb', ↓reduceDIte]
    have : ((hFinR b hb').toFinset.card : ℕ∞) ≤ N₂ := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]; exact hR b hb'
    exact Nat.cast_le.mp this
  have hCard : F.card ≤ N₁ * N₂ := calc
    F.card ≤ ∑ b ∈ hFinB.toFinset, (if hb : b ∈ B then (hFinR b hb).toFinset else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ hFinB.toFinset, N₂ := Finset.sum_le_sum hRCard
    _ = hFinB.toFinset.card * N₂ := by simp
    _ ≤ N₁ * N₂ := Nat.mul_le_mul_right N₂ hBCard
  exact Nat.cast_le.mpr hCard

/-- Proposition 4.8 (`prop:same-min`, forward direction): if `G` is a functional reparameterization
of `φ`, then `reparamToProj G F` translates any `l`-dimensional bounded-preimage reparameterization
`F` of `φ` into one of `∃ x̄, G(x̄, ȳ)`. -/
theorem reparamToProj_boundedPreimage {k m d l : ℕ} {C : Set (CountableChain k)}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    {F : ChainMSOFormula k (m + l) 0}
    (hG : IsReparameterization C φ d G) (hF : IsBoundedPreimageReparam C φ l F) :
    IsBoundedPreimageReparam C (projImageFormula G) l (reparamToProj G F) := by
  obtain ⟨NG, hNG⟩ := hG.bounded_preimage
  obtain ⟨NF, hNF⟩ := hF.bounded_preimage
  refine ⟨?_, ⟨NF, ?_⟩⟩
  · intro M hM b
    rw [realize_projImageFormula]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨a₀, ha₀, hMin⟩ :=
        exists_lexMin_of_encard_le (S := { a | G.Realize M.toChain (Fin.append a b) Fin.elim0 })
          ⟨a, ha⟩ (hNG M hM b)
      have hφa₀ : φ.Realize M.toChain a₀ Fin.elim0 := (hG.same_domain M hM a₀).mpr ⟨b, ha₀⟩
      obtain ⟨u, hu⟩ := (hF.same_domain M hM a₀).mp hφa₀
      exact ⟨u, (realize_reparamToProj G F b u).mpr ⟨a₀, hu, ha₀, hMin⟩⟩
    · rintro ⟨u, hu⟩
      obtain ⟨a, _, haG, _⟩ := (realize_reparamToProj G F b u).mp hu
      exact ⟨a, haG⟩
  · intro M hM u
    let A := { b : Fin d → M.carrier | (reparamToProj G F).Realize M.toChain (Fin.append b u)
      Fin.elim0 }
    let B := { a : Fin m → M.carrier | F.Realize M.toChain (Fin.append a u) Fin.elim0 }
    have hEx : ∀ b, b ∈ A → ∃ a, F.Realize M.toChain (Fin.append a u) Fin.elim0 ∧
        G.Realize M.toChain (Fin.append a b) Fin.elim0 := by
      intro b hb
      obtain ⟨a, hFa, hGa, _⟩ := (realize_reparamToProj G F b u).mp hb
      exact ⟨a, hFa, hGa⟩
    have hLe : A.encard ≤ B.encard :=
      encard_le_of_inj_into
        (fun b hb => Classical.choose (hEx b hb))
        (fun b hb => (Classical.choose_spec (hEx b hb)).1)
        (fun b₁ hb₁ b₂ hb₂ hEq => by
          have h1 := (Classical.choose_spec (hEx b₁ hb₁)).2
          have h2 := (Classical.choose_spec (hEx b₂ hb₂)).2
          rw [hEq] at h1
          exact hG.functional M hM _ b₁ b₂ h1 h2)
    exact le_trans hLe (hNF M hM u)

theorem reparamToProj_functional {k m d l : ℕ} {C : Set (CountableChain k)}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    {F : ChainMSOFormula k (m + l) 0}
    (hG : IsReparameterization C φ d G) (hF : IsReparameterization C φ l F) :
    IsReparameterization C (projImageFormula G) l (reparamToProj G F) where
  toIsBoundedPreimageReparam := reparamToProj_boundedPreimage hG hF.toIsBoundedPreimageReparam
  functional M hM b u₁ u₂ h₁ h₂ := by
    obtain ⟨a₁, hF₁, hG₁, hMin₁⟩ := (realize_reparamToProj G F b u₁).mp h₁
    obtain ⟨a₂, hF₂, hG₂, hMin₂⟩ := (realize_reparamToProj G F b u₂).mp h₂
    have haEq : a₁ = a₂ := toLex.injective (le_antisymm (hMin₁ a₂ hG₂) (hMin₂ a₁ hG₁))
    subst haEq
    exact hF.functional M hM a₁ u₁ u₂ hF₁ hF₂

/-- Proposition 4.8 (`prop:same-min`, backward direction): `reparamFromProj G H` translates any
`l`-dimensional bounded-preimage / functional / coordinate reparameterization `H` of
`∃ x̄, G(x̄, ȳ)` back to `φ(x̄)`. -/
theorem reparamFromProj_boundedPreimage {k m d l : ℕ} {C : Set (CountableChain k)}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    {H : ChainMSOFormula k (d + l) 0}
    (hG : IsBoundedPreimageReparam C φ d G)
    (hH : IsBoundedPreimageReparam C (projImageFormula G) l H) :
    IsBoundedPreimageReparam C φ l (reparamFromProj G H) := by
  obtain ⟨NG, hNG⟩ := hG.bounded_preimage
  obtain ⟨NH, hNH⟩ := hH.bounded_preimage
  refine ⟨?_, ⟨NH * NG, ?_⟩⟩
  · intro M hM a
    rw [hG.same_domain M hM a]
    constructor
    · rintro ⟨b, hb⟩
      have hProj : (projImageFormula G).Realize M.toChain b Fin.elim0 :=
        (realize_projImageFormula G b).mpr ⟨a, hb⟩
      obtain ⟨u, hu⟩ := (hH.same_domain M hM b).mp hProj
      exact ⟨u, (realize_reparamFromProj G H a u).mpr ⟨b, hb, hu⟩⟩
    · rintro ⟨u, hu⟩
      obtain ⟨b, hb, _⟩ := (realize_reparamFromProj G H a u).mp hu
      exact ⟨b, hb⟩
  · intro M hM u
    have hSub : { a : Fin m → M.carrier |
        (reparamFromProj G H).Realize M.toChain (Fin.append a u) Fin.elim0 } ⊆
        ⋃ b ∈ { b : Fin d → M.carrier | H.Realize M.toChain (Fin.append b u) Fin.elim0 },
          { a : Fin m → M.carrier | G.Realize M.toChain (Fin.append a b) Fin.elim0 } := by
      intro a ha
      obtain ⟨b, hGb, hHb⟩ := (realize_reparamFromProj G H a u).mp ha
      exact Set.mem_biUnion hHb hGb
    exact le_trans (Set.encard_le_encard hSub)
      (encard_biUnion_fin_bound (hNH M hM u) (fun b _ => hNG M hM b))

theorem reparamFromProj_functional {k m d l : ℕ} {C : Set (CountableChain k)}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    {H : ChainMSOFormula k (d + l) 0}
    (hG : IsReparameterization C φ d G)
    (hH : IsReparameterization C (projImageFormula G) l H) :
    IsReparameterization C φ l (reparamFromProj G H) where
  toIsBoundedPreimageReparam :=
    reparamFromProj_boundedPreimage hG.toIsBoundedPreimageReparam hH.toIsBoundedPreimageReparam
  functional M hM a u₁ u₂ h₁ h₂ := by
    obtain ⟨b₁, hG₁, hH₁⟩ := (realize_reparamFromProj G H a u₁).mp h₁
    obtain ⟨b₂, hG₂, hH₂⟩ := (realize_reparamFromProj G H a u₂).mp h₂
    have hbEq : b₁ = b₂ := hG.functional M hM a b₁ b₂ hG₁ hG₂
    subst hbEq
    exact hH.functional M hM b₁ u₁ u₂ hH₁ hH₂

theorem reparamFromProj_coord {k m d l : ℕ} {C : Set (CountableChain k)}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    {H : ChainMSOFormula k (d + l) 0}
    (hG : IsCoordReparameterization C φ d G)
    (hH : IsCoordReparameterization C (projImageFormula G) l H) :
    IsCoordReparameterization C φ l (reparamFromProj G H) := by
  refine ⟨reparamFromProj_functional hG.1 hH.1, fun M hM a u hu r => ?_⟩
  obtain ⟨b, hGb, hHb⟩ := (realize_reparamFromProj G H a u).mp hu
  obtain ⟨j, hj⟩ := hH.2 M hM b u hHb r
  obtain ⟨i, hi⟩ := hG.2 M hM a b hGb j
  exact ⟨i, hj.trans hi⟩

/-- Proposition 4.8 (`prop:same-min`, combined statement). -/
theorem prop_same_min {k m d l : ℕ} {C : Set (CountableChain k)}
    {φ : ChainMSOFormula k m 0} {G : ChainMSOFormula k (m + d) 0}
    (hG : IsReparameterization C φ d G) :
    (∀ F : ChainMSOFormula k (m + l) 0,
      IsReparameterization C φ l F →
      IsReparameterization C (projImageFormula G) l (reparamToProj G F)) ∧
    (∀ H : ChainMSOFormula k (d + l) 0,
      IsReparameterization C (projImageFormula G) l H →
      IsReparameterization C φ l (reparamFromProj G H)) :=
  ⟨fun _ hF => reparamToProj_functional hG hF, fun _ hH => reparamFromProj_functional hG hH⟩

/-! ### Padding and Lemma 4.9 (`lem:disj-max`) -/

/-- Computably pad a `d`-dimensional reparameterization `G(x̄, ȳ)` of an `(m + 1)`-ary formula to
dimension `D ≥ d` by setting extra image coordinates `y_r = x_0` for `d ≤ r < D`. -/
def padCoordReparam {k m d D : ℕ} (h : d ≤ D) (G : ChainMSOFormula k ((m + 1) + d) 0) :
    ChainMSOFormula k ((m + 1) + D) 0 :=
  let Gpad : ChainMSOFormula k ((m + 1) + D) 0 :=
    ChainMSOFormula.reindex
      (Fin.addCases (Fin.castAdd D) (fun j => Fin.natAdd (m + 1) (Fin.castLE h j))) Fin.elim0 G
  let eqPad : ChainMSOFormula k ((m + 1) + D) 0 :=
    ChainMSOFormula.bigAnd (((List.finRange D).filter (fun r => d ≤ r.1)).map fun r =>
      ChainMSOFormula.eq (Fin.natAdd (m + 1) r) (Fin.castAdd D 0))
  Gpad.and eqPad

theorem realize_padCoordReparam {k m d D : ℕ} (h : d ≤ D)
    {M : Chain.{0} k} (G : ChainMSOFormula k ((m + 1) + d) 0)
    (a : Fin (m + 1) → M.carrier) (b : Fin D → M.carrier) :
    (padCoordReparam h G).Realize M (Fin.append a b) Fin.elim0 ↔
      G.Realize M (Fin.append a (fun j : Fin d => b (Fin.castLE h j))) Fin.elim0 ∧
      ∀ r : Fin D, d ≤ r.1 → b r = a 0 := by
  rw [padCoordReparam, ChainMSOFormula.realize_and, ChainMSOFormula.realize_reindex,
    ChainMSOFormula.realize_bigAnd]
  have hE0 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext j; exact j.elim0
  have hApp : Fin.append a b ∘
      Fin.addCases (Fin.castAdd D) (fun j => Fin.natAdd (m + 1) (Fin.castLE h j)) =
      Fin.append a (fun j : Fin d => b (Fin.castLE h j)) := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  rw [hApp, hE0]
  refine and_congr Iff.rfl ?_
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro hall r hr
    have hEq := hall _ ⟨r, hr, rfl⟩
    simpa only [ChainMSOFormula.realize_eq, Fin.append_right, Fin.append_left] using hEq
  · rintro hall _ ⟨r, hr, rfl⟩
    simpa only [ChainMSOFormula.realize_eq, Fin.append_right, Fin.append_left] using hall r hr

theorem padCoordReparam_boundedPreimage {k m d D : ℕ} (h : d ≤ D)
    {C : Set (CountableChain k)} {φ : ChainMSOFormula k (m + 1) 0}
    {G : ChainMSOFormula k ((m + 1) + d) 0}
    (hG : IsBoundedPreimageReparam C φ d G) :
    IsBoundedPreimageReparam C φ D (padCoordReparam h G) := by
  obtain ⟨N, hN⟩ := hG.bounded_preimage
  refine ⟨?_, ⟨N, ?_⟩⟩
  · intro M hM a
    rw [hG.same_domain M hM a]
    constructor
    · rintro ⟨b, hb⟩
      let b' : Fin D → M.carrier := fun r =>
        if hr : r.1 < d then b ⟨r.1, hr⟩ else a 0
      refine ⟨b', (realize_padCoordReparam h G a b').mpr ⟨?_, ?_⟩⟩
      · have hEq : (fun j : Fin d => b' (Fin.castLE h j)) = b := by
          funext j; simp [b', j.2]
        rwa [hEq]
      · intro r hr
        have hnot : ¬ r.1 < d := by omega
        simp [b', hnot]
    · rintro ⟨b', hb'⟩
      exact ⟨fun j => b' (Fin.castLE h j), ((realize_padCoordReparam h G a b').mp hb').1⟩
  · intro M hM b'
    have hSub : { a | (padCoordReparam h G).Realize M.toChain (Fin.append a b') Fin.elim0 } ⊆
        { a | G.Realize M.toChain (Fin.append a (fun j => b' (Fin.castLE h j))) Fin.elim0 } := by
      intro a ha; exact ((realize_padCoordReparam h G a b').mp ha).1
    exact le_trans (Set.encard_le_encard hSub) (hN M hM (fun j => b' (Fin.castLE h j)))

theorem padCoordReparam_functional {k m d D : ℕ} (h : d ≤ D)
    {C : Set (CountableChain k)} {φ : ChainMSOFormula k (m + 1) 0}
    {G : ChainMSOFormula k ((m + 1) + d) 0}
    (hG : IsReparameterization C φ d G) :
    IsReparameterization C φ D (padCoordReparam h G) where
  toIsBoundedPreimageReparam := padCoordReparam_boundedPreimage h hG.toIsBoundedPreimageReparam
  functional M hM a b₁ b₂ h₁ h₂ := by
    obtain ⟨hG₁, hEq₁⟩ := (realize_padCoordReparam h G a b₁).mp h₁
    obtain ⟨hG₂, hEq₂⟩ := (realize_padCoordReparam h G a b₂).mp h₂
    have hRestr := hG.functional M hM a _ _ hG₁ hG₂
    funext r
    by_cases hr : r.1 < d
    · exact congrFun hRestr ⟨r.1, hr⟩
    · have hge : d ≤ r.1 := by omega
      exact (hEq₁ r hge).trans (hEq₂ r hge).symm

theorem padCoordReparam_coord {k m d D : ℕ} (h : d ≤ D)
    {C : Set (CountableChain k)} {φ : ChainMSOFormula k (m + 1) 0}
    {G : ChainMSOFormula k ((m + 1) + d) 0}
    (hG : IsCoordReparameterization C φ d G) :
    IsCoordReparameterization C φ D (padCoordReparam h G) := by
  refine ⟨padCoordReparam_functional h hG.1, fun M hM a b hb r => ?_⟩
  obtain ⟨hGb, hEq⟩ := (realize_padCoordReparam h G a b).mp hb
  by_cases hr : r.1 < d
  · exact hG.2 M hM a _ hGb ⟨r.1, hr⟩
  · exact ⟨0, hEq r (by omega)⟩

/-- Maximum dimension among a finite list of disjuncts `(d_j, ψ_j, G_j)`. -/
@[expose]
def disjMaxDim {k m : ℕ}
    (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0)) : ℕ :=
  L.foldr (fun p acc => max p.1 acc) 0

private theorem le_disjMaxDim {k m : ℕ} :
    ∀ (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0))
      (p : Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0),
      p ∈ L → p.1 ≤ disjMaxDim L
  | [], _, h => nomatch h
  | _ :: rest, p, hp => by
      simp only [disjMaxDim, List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (le_disjMaxDim rest p hmem) (le_max_right _ _)

theorem disjMaxDim_le_of_forall_le {k m B : ℕ} :
    ∀ (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0)),
      (∀ p ∈ L, p.1 ≤ B) → disjMaxDim L ≤ B
  | [], _ => Nat.zero_le B
  | p :: rest, h => by
      simp only [disjMaxDim, List.foldr_cons]
      exact max_le (h p List.mem_cons_self)
        (disjMaxDim_le_of_forall_le rest (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- Helper building the priority-ordered disjunction reparameterization at fixed target
dimension `D` (`lem:disj-max`). -/
private def disjReparamAux {k m : ℕ} (D : ℕ) :
    (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0)) →
    (∀ p ∈ L, p.1 ≤ D) → ChainMSOFormula k ((m + 1) + D) 0
  | [], _ => ChainMSOFormula.falsum
  | ⟨d, ψ, G⟩ :: rest, hLe =>
      let head : ChainMSOFormula k ((m + 1) + D) 0 :=
        (ChainMSOFormula.reindex (Fin.castAdd D) Fin.elim0 ψ).and
          (padCoordReparam (hLe ⟨d, ψ, G⟩ List.mem_cons_self) G)
      let tail : ChainMSOFormula k ((m + 1) + D) 0 :=
        (ChainMSOFormula.reindex (Fin.castAdd D) Fin.elim0 ψ).not.and
          (disjReparamAux D rest (fun p hp => hLe p (List.mem_cons_of_mem _ hp)))
      head.or tail

/-- Computable `disjMaxDim L`-dimensional reparameterization for `⋁_j ψ_j` (`lem:disj-max`,
`n = m + 1 ≥ 1`). -/
def disjReparamFormula {k m : ℕ}
    (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0)) :
    ChainMSOFormula k ((m + 1) + disjMaxDim L) 0 :=
  disjReparamAux (disjMaxDim L) L (le_disjMaxDim L)

theorem realize_castAdd_reindex {k m D : ℕ} {M : Chain.{0} k}
    (ψ : ChainMSOFormula k m 0) (a : Fin m → M.carrier) (b : Fin D → M.carrier) :
    (ChainMSOFormula.reindex (Fin.castAdd D) Fin.elim0 ψ).Realize M (Fin.append a b) Fin.elim0 ↔
      ψ.Realize M a Fin.elim0 := by
  rw [ChainMSOFormula.realize_reindex]
  have h1 : Fin.append a b ∘ Fin.castAdd D = a := by funext i; simp
  have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext j; exact j.elim0
  rw [h1, h2]

private theorem disjReparamAux_boundedPreimage {k m D : ℕ} {C : Set (CountableChain k)} :
    ∀ (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0))
      (hLe : ∀ p ∈ L, p.1 ≤ D),
      (∀ p ∈ L, IsBoundedPreimageReparam C p.2.1 p.1 p.2.2) →
      IsBoundedPreimageReparam C (ChainMSOFormula.bigOr (L.map (fun p => p.2.1))) D
        (disjReparamAux D L hLe)
  | [], _, _ => by
      refine ⟨fun M _ a => ?_, ⟨0, fun M _ b => by simp [disjReparamAux]⟩⟩
      simp only [List.map_nil, ChainMSOFormula.realize_bigOr, List.not_mem_nil, false_and,
        exists_false, disjReparamAux, ChainMSOFormula.realize_falsum]
  | ⟨d, ψ, G⟩ :: rest, hLe, hAll => by
      have hHead := padCoordReparam_boundedPreimage (hLe ⟨d, ψ, G⟩ List.mem_cons_self)
        (hAll ⟨d, ψ, G⟩ List.mem_cons_self)
      have hTail := disjReparamAux_boundedPreimage rest
        (fun p hp => hLe p (List.mem_cons_of_mem _ hp))
        (fun p hp => hAll p (List.mem_cons_of_mem _ hp))
      obtain ⟨N₁, hN₁⟩ := hHead.bounded_preimage
      obtain ⟨N₂, hN₂⟩ := hTail.bounded_preimage
      refine ⟨?_, ⟨N₁ + N₂, ?_⟩⟩
      · intro M hM a
        have hBigCons : (ChainMSOFormula.bigOr
            ((⟨d, ψ, G⟩ :: rest).map (fun p => p.2.1))).Realize M.toChain a Fin.elim0 ↔
            ψ.Realize M.toChain a Fin.elim0 ∨
            (ChainMSOFormula.bigOr (rest.map (fun p => p.2.1))).Realize M.toChain a Fin.elim0 := by
          simp only [List.map_cons, ChainMSOFormula.realize_bigOr, List.mem_cons,
            exists_eq_or_imp]
        rw [hBigCons]
        simp only [disjReparamAux, ChainMSOFormula.realize_or, ChainMSOFormula.realize_and,
          ChainMSOFormula.realize_not, realize_castAdd_reindex]
        constructor
        · rintro (hψ | hRest)
          · obtain ⟨b, hb⟩ := (hHead.same_domain M hM a).mp hψ
            exact ⟨b, Or.inl ⟨hψ, hb⟩⟩
          · by_cases hψ : ψ.Realize M.toChain a Fin.elim0
            · obtain ⟨b, hb⟩ := (hHead.same_domain M hM a).mp hψ
              exact ⟨b, Or.inl ⟨hψ, hb⟩⟩
            · obtain ⟨b, hb⟩ := (hTail.same_domain M hM a).mp hRest
              exact ⟨b, Or.inr ⟨hψ, hb⟩⟩
        · rintro ⟨b, ⟨hψ, _⟩ | ⟨_, hRest⟩⟩
          · exact Or.inl hψ
          · exact Or.inr ((hTail.same_domain M hM a).mpr ⟨b, hRest⟩)
      · intro M hM b
        have hSub : { a : Fin (m + 1) → M.carrier |
            (disjReparamAux D (⟨d, ψ, G⟩ :: rest) hLe).Realize M.toChain
              (Fin.append a b) Fin.elim0 } ⊆
            { a | (padCoordReparam (hLe ⟨d, ψ, G⟩ List.mem_cons_self) G).Realize
                M.toChain (Fin.append a b) Fin.elim0 } ∪
            { a | (disjReparamAux D rest (fun p hp => hLe p (List.mem_cons_of_mem _ hp))).Realize
                M.toChain (Fin.append a b) Fin.elim0 } := by
          intro a ha
          simp only [disjReparamAux, ChainMSOFormula.realize_or, ChainMSOFormula.realize_and] at ha
          rcases ha with ⟨_, h1⟩ | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        calc _ ≤ _ := Set.encard_le_encard hSub
          _ ≤ _ + _ := Set.encard_union_le _ _
          _ ≤ (N₁ : ℕ∞) + (N₂ : ℕ∞) := add_le_add (hN₁ M hM b) (hN₂ M hM b)
          _ = ((N₁ + N₂ : ℕ) : ℕ∞) := by simp

private theorem disjReparamAux_functional {k m D : ℕ} {C : Set (CountableChain k)} :
    ∀ (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0))
      (hLe : ∀ p ∈ L, p.1 ≤ D),
      (∀ p ∈ L, IsReparameterization C p.2.1 p.1 p.2.2) →
      IsReparameterization C (ChainMSOFormula.bigOr (L.map (fun p => p.2.1))) D
        (disjReparamAux D L hLe)
  | [], _, _ =>
      { toIsBoundedPreimageReparam :=
          disjReparamAux_boundedPreimage [] (fun _ h => nomatch h) (fun _ h => nomatch h)
        functional := fun _ _ _ _ _ h => h.elim }
  | ⟨d, ψ, G⟩ :: rest, hLe, hAll =>
      { toIsBoundedPreimageReparam :=
          disjReparamAux_boundedPreimage (⟨d, ψ, G⟩ :: rest) hLe
            (fun p hp => (hAll p hp).toIsBoundedPreimageReparam)
        functional := fun M hM a b₁ b₂ h₁ h₂ => by
          have hHead := padCoordReparam_functional (hLe ⟨d, ψ, G⟩ List.mem_cons_self)
            (hAll ⟨d, ψ, G⟩ List.mem_cons_self)
          have hTail := disjReparamAux_functional rest
            (fun p hp => hLe p (List.mem_cons_of_mem _ hp))
            (fun p hp => hAll p (List.mem_cons_of_mem _ hp))
          simp only [disjReparamAux, ChainMSOFormula.realize_or, ChainMSOFormula.realize_and,
            ChainMSOFormula.realize_not, realize_castAdd_reindex] at h₁ h₂
          rcases h₁ with ⟨hψ, hG₁⟩ | ⟨hnψ, hR₁⟩ <;> rcases h₂ with ⟨hψ', hG₂⟩ | ⟨hnψ', hR₂⟩
          · exact hHead.functional M hM a b₁ b₂ hG₁ hG₂
          · exact (hnψ' hψ).elim
          · exact (hnψ hψ').elim
          · exact hTail.functional M hM a b₁ b₂ hR₁ hR₂ }

private theorem disjReparamAux_coord {k m D : ℕ} {C : Set (CountableChain k)} :
    ∀ (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0))
      (hLe : ∀ p ∈ L, p.1 ≤ D),
      (∀ p ∈ L, IsCoordReparameterization C p.2.1 p.1 p.2.2) →
      IsCoordReparameterization C (ChainMSOFormula.bigOr (L.map (fun p => p.2.1))) D
        (disjReparamAux D L hLe)
  | [], _, _ =>
      ⟨disjReparamAux_functional [] (fun _ h => nomatch h) (fun _ h => nomatch h),
        fun _ _ _ _ h => h.elim⟩
  | ⟨d, ψ, G⟩ :: rest, hLe, hAll => by
      refine ⟨disjReparamAux_functional (⟨d, ψ, G⟩ :: rest) hLe (fun p hp => (hAll p hp).1),
        fun M hM a b hb r => ?_⟩
      have hHead := padCoordReparam_coord (hLe ⟨d, ψ, G⟩ List.mem_cons_self)
        (hAll ⟨d, ψ, G⟩ List.mem_cons_self)
      have hTail := disjReparamAux_coord rest
        (fun p hp => hLe p (List.mem_cons_of_mem _ hp))
        (fun p hp => hAll p (List.mem_cons_of_mem _ hp))
      simp only [disjReparamAux, ChainMSOFormula.realize_or, ChainMSOFormula.realize_and] at hb
      rcases hb with ⟨_, hG⟩ | ⟨_, hR⟩
      · exact hHead.2 M hM a b hG r
      · exact hTail.2 M hM a b hR r

/-- Lemma 4.9 (`lem:disj-max`) for formulas of arity `n = m + 1 ≥ 1`: given `d_j`-dimensional
reparameterizations of `ψ_1, ..., ψ_k`, `disjReparamFormula` effectively constructs a
`max_j d_j`-dimensional reparameterization of `⋁_j ψ_j` (preserving bounded-preimage, functional,
and coordinate properties). -/
theorem lem_disj_max {k m : ℕ} {C : Set (CountableChain k)}
    (L : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0)) :
    ((∀ p ∈ L, IsBoundedPreimageReparam C p.2.1 p.1 p.2.2) →
      IsBoundedPreimageReparam C (ChainMSOFormula.bigOr (L.map (fun p => p.2.1)))
        (disjMaxDim L) (disjReparamFormula L)) ∧
    ((∀ p ∈ L, IsReparameterization C p.2.1 p.1 p.2.2) →
      IsReparameterization C (ChainMSOFormula.bigOr (L.map (fun p => p.2.1)))
        (disjMaxDim L) (disjReparamFormula L)) ∧
    ((∀ p ∈ L, IsCoordReparameterization C p.2.1 p.1 p.2.2) →
      IsCoordReparameterization C (ChainMSOFormula.bigOr (L.map (fun p => p.2.1)))
        (disjMaxDim L) (disjReparamFormula L)) :=
  ⟨disjReparamAux_boundedPreimage L (le_disjMaxDim L),
   disjReparamAux_functional L (le_disjMaxDim L),
   disjReparamAux_coord L (le_disjMaxDim L)⟩

/-! ### Shift Automorphism of `(ℚ, <)` and Case-1 Counterexamples at Arity `n = 0` -/

/-- Translation automorphism `q ↦ q + 1` of `ratChain = (ℚ, <)`. -/
private def ratShiftEquiv : ChainEquiv ratChain.toChain ratChain.toChain where
  toOrderIso :=
    { toFun := fun (q : ℚ) => q + 1
      invFun := fun (q : ℚ) => q - 1
      left_inv := fun (q : ℚ) => add_sub_cancel_right q 1
      right_inv := fun (q : ℚ) => sub_add_cancel q 1
      map_rel_iff' := fun {a b : ℚ} => by
        change a + 1 ≤ b + 1 ↔ a ≤ b; constructor <;> intro h <;> linarith }
  map_pred p := p.elim0

/-- No `m`-dimensional (`m ≥ 1`) functional reparameterization of `⊤` exists on any class
containing `ratChain = (ℚ, <)` (fixed-point obstruction via `q ↦ q + 1`). -/
theorem no_pos_dim_functional_reparam_top_of_ratChain {C : Set (CountableChain 0)}
    (hRat : ratChain ∈ C) {m : ℕ} (hm : 1 ≤ m)
    (G : ChainMSOFormula 0 (0 + m) 0) :
    ¬ IsReparameterization C (ChainMSOFormula.top : ChainMSOFormula 0 0 0) m G := by
  intro hRep
  obtain ⟨b, hb⟩ :=
    (hRep.same_domain ratChain hRat Fin.elim0).mp ChainMSOFormula.realize_top
  let bQ : Fin m → ℚ := b
  let b' : Fin m → ratChain.carrier := fun j => bQ j + 1
  have hTy := chainType_congr ratShiftEquiv G.qr (Fin.append Fin.elim0 b) Fin.elim0
  have hV : (fun j : Fin 0 => ratShiftEquiv.toOrderIso '' Fin.elim0 j) = Fin.elim0 := by
    funext j; exact j.elim0
  rw [hV] at hTy
  have hShift : ratShiftEquiv.toOrderIso ∘ Fin.append Fin.elim0 b =
      Fin.append Fin.elim0 b' := by
    funext j
    let j' : Fin m := ⟨j.1, by have := j.2; omega⟩
    have hj : j = Fin.natAdd 0 j' := Fin.ext (by simp [j'])
    rw [Function.comp_apply, hj, Fin.append_right, Fin.append_right]
    rfl
  rw [hShift] at hTy
  have hb' : G.Realize ratChain.toChain (Fin.append Fin.elim0 b') Fin.elim0 :=
    (realize_iff_of_chainType_eq hTy (le_refl _)).mpr hb
  have hEq := hRep.functional ratChain hRat Fin.elim0 b b' hb hb'
  have h0 : bQ ⟨0, hm⟩ = bQ ⟨0, hm⟩ + 1 := congrFun hEq ⟨0, hm⟩
  linarith

/-- Case-1 counterexample to Lemma 4.9 (`lem:disj-max`, `main.tex:996-1002`) at arity `n = 0`:
over `C = chainClassOf isNonemptySentence`, `ψ_1 = ⊤` admits a `0`-dimensional functional
reparameterization and `ψ_2 = hasMinSentence` admits a `1`-dimensional functional
reparameterization, yet `ψ_1 ∨ ψ_2` admits no `1`-dimensional (`max 0 1 = 1`) functional
reparameterization. -/
theorem lem_disj_max_literal_counterexample :
    let C := chainClassOf (isNonemptySentence (k := 0))
    let ψ₁ : ChainMSOFormula 0 0 0 := ChainMSOFormula.top
    let ψ₂ : ChainMSOFormula 0 0 0 := hasMinSentence
    (∃ G₁ : ChainMSOFormula 0 (0 + 0) 0, IsReparameterization C ψ₁ 0 G₁) ∧
    (∃ G₂ : ChainMSOFormula 0 (0 + 1) 0, IsReparameterization C ψ₂ 1 G₂) ∧
    (¬ ∃ G : ChainMSOFormula 0 (0 + 1) 0, IsReparameterization C (ψ₁.or ψ₂) 1 G) := by
  intro C ψ₁ ψ₂
  refine ⟨⟨ChainMSOFormula.top, ⟨⟨fun _ _ _ => by simp [ψ₁], ⟨1, fun M _ b => by
      have hSub : { a : Fin 0 → M.carrier |
          (ChainMSOFormula.top : ChainMSOFormula 0 0 0).Realize
            M.toChain (Fin.append a b) Fin.elim0 } ⊆
          ({Fin.elim0} : Set (Fin 0 → M.carrier)) := by
        intro a _; simp only [Set.mem_singleton_iff]; funext i; exact i.elim0
      calc _ ≤ ({Fin.elim0} : Set (Fin 0 → M.carrier)).encard := Set.encard_le_encard hSub
        _ = 1 := Set.encard_singleton _⟩⟩,
      fun _ _ _ _ _ _ _ => by funext j; exact j.elim0⟩⟩,
    ⟨isMinFormula, ⟨⟨fun M _ a => by
      change hasMinSentence.Realize M.toChain a Fin.elim0 ↔ _
      have ha : a = Fin.elim0 := by funext i; exact i.elim0
      subst ha
      rw [realize_hasMinSentence]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨fun _ => x, ?_⟩
        have hEq : Fin.append Fin.elim0 (fun _ : Fin 1 => x) = Fin.snoc Fin.elim0 x := by
          funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
        rw [hEq]
        exact (realize_isMinFormula x).mpr hx
      · rintro ⟨b, hb⟩
        refine ⟨b 0, ?_⟩
        have hEq : Fin.append Fin.elim0 b = Fin.snoc Fin.elim0 (b 0) := by
          funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
        rw [hEq] at hb
        exact (realize_isMinFormula (b 0)).mp hb,
      ⟨1, fun M _ b => by
        have hSub : { a : Fin 0 → M.carrier |
            isMinFormula.Realize M.toChain (Fin.append a b) Fin.elim0 } ⊆
            ({Fin.elim0} : Set (Fin 0 → M.carrier)) := by
          intro a _; simp only [Set.mem_singleton_iff]; funext i; exact i.elim0
        calc _ ≤ ({Fin.elim0} : Set (Fin 0 → M.carrier)).encard := Set.encard_le_encard hSub
          _ = 1 := Set.encard_singleton _⟩⟩,
      fun M _ a b₁ b₂ h₁ h₂ => by
        have hEq1 : Fin.append a b₁ = Fin.snoc Fin.elim0 (b₁ 0) := by
          funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
        have hEq2 : Fin.append a b₂ = Fin.snoc Fin.elim0 (b₂ 0) := by
          funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; rfl
        rw [hEq1] at h₁; rw [hEq2] at h₂
        have hm₁ := (realize_isMinFormula (b₁ 0)).mp h₁
        have hm₂ := (realize_isMinFormula (b₂ 0)).mp h₂
        funext i
        have hi : i = 0 := Fin.ext (by omega); subst hi
        exact le_antisymm (not_lt.mp (hm₁ (b₂ 0))) (not_lt.mp (hm₂ (b₁ 0)))⟩⟩, ?_⟩
  rintro ⟨G, hG⟩
  have hRat : ratChain ∈ C := realize_isNonemptySentence.mpr ⟨(0 : ℚ)⟩
  have hTop : IsReparameterization C ψ₁ 1 G :=
    { same_domain := fun M hM a => by
        have hs := hG.same_domain M hM a
        simpa [ψ₁] using hs
      bounded_preimage := hG.bounded_preimage
      functional := hG.functional }
  exact no_pos_dim_functional_reparam_top_of_ratChain hRat (le_refl 1) G hTop

/-- Case-1 counterexample to the literal "exact `m`-dimensional functional reparameterization"
clause of Theorem 4.1 (`thm:m-dim-reparam`, `main.tex:706-723`) at arity `n = 0` and any `m ≥ 1`:
over `C = chainClassOf isNonemptySentence`, `φ = ⊤` admits an `m`-dimensional bounded-preimage
reparameterization (`G = ⊤`), yet admits no `m`-dimensional functional reparameterization. -/
theorem thm_m_dim_reparam_zero_arity_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let C := chainClassOf (isNonemptySentence (k := 0))
    let φ : ChainMSOFormula 0 0 0 := ChainMSOFormula.top
    (∃ G : ChainMSOFormula 0 (0 + m) 0, IsBoundedPreimageReparam C φ m G) ∧
    (¬ ∃ G : ChainMSOFormula 0 (0 + m) 0, IsReparameterization C φ m G) := by
  intro C φ
  refine ⟨⟨ChainMSOFormula.top, ⟨fun M hM _ => by
      have ⟨x⟩ := realize_isNonemptySentence.mp hM
      exact ⟨fun _ => ⟨fun _ => x, ChainMSOFormula.realize_top⟩,
        fun _ => ChainMSOFormula.realize_top⟩,
    ⟨1, fun M _ b => by
      have hSub : { a : Fin 0 → M.carrier |
          (ChainMSOFormula.top : ChainMSOFormula 0 (0 + m) 0).Realize
            M.toChain (Fin.append a b) Fin.elim0 } ⊆
          ({Fin.elim0} : Set (Fin 0 → M.carrier)) := by
        intro a _; simp only [Set.mem_singleton_iff]; funext i; exact i.elim0
      calc _ ≤ ({Fin.elim0} : Set (Fin 0 → M.carrier)).encard := Set.encard_le_encard hSub
        _ = 1 := Set.encard_singleton _⟩⟩⟩, ?_⟩
  rintro ⟨G, hG⟩
  have hRat : ratChain ∈ C := realize_isNonemptySentence.mpr ⟨(0 : ℚ)⟩
  exact no_pos_dim_functional_reparam_top_of_ratChain hRat hm G hG

end Papers.arxiv_2605_18248

end
