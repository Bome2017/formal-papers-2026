module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zinchenko, "Two Types of Cards in
   Kelly-Ulam Conjecture", arXiv:2611.13728 (v1), https://arxiv.org/abs/2611.13728v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13728.Reduction
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-!
# Two Types of Cards in the Kelly–Ulam Conjecture: Modules and Regular Cards

This module formalizes Section 6.1 (Module decomposition and reconstruction: `l6.1`, `l6.2`,
`l6.3`, `t6.4`) and Section 9.2 (`l9.2`, cards of regular graphs) of Max Zinchenko,
*Two Types of Cards in Kelly-Ulam Conjecture* (`arXiv:2611.13728v1`), reusing
`SimpleGraph.IsModule` from `PaperLib.Combinatorics.StructuralDecomposition.Modular`.

## Main declarations

* `Papers.arxiv_2611_13728.embCount`: count `emb(F, G)` of induced embeddings `F ↪g G`.
* `Papers.arxiv_2611_13728.embInCount`: count `emb_X(F, G)` of embeddings into `X ⊆ V`.
* `Papers.arxiv_2611_13728.embCount_eq_of_sameDeck`: Lemma 6.1 (`l6.1`).
* `Papers.arxiv_2611_13728.outCount`: count `out(S; G)` of complementary embeddings
  respecting module adjacency.
* `Papers.arxiv_2611_13728.embCount_eq_sum_embInCount_mul_outCount`: Lemma 6.2 (`l6.2`).
* `Papers.arxiv_2611_13728.isModule_and_outCount_eq`: Lemma 6.3(a) (`l6.3`).
* `Papers.arxiv_2611_13728.embInCount_eq_of_sameDeck_of_isModule`: Lemma 6.3(b) (`l6.3`).
* `Papers.arxiv_2611_13728.iso_of_sameDeck_of_isModule`: Theorem 6.4 (`t6.4`).
* `Papers.arxiv_2611_13728.card_iso_of_regular_of_cards_iso`: Lemma 9.2 (`l9.2`).

## Source correspondence

* Section 6.1 (`Ulam_s_conjecture________________.tex:947-1007`): `embCount`, `embInCount`,
  `embCount_eq_of_sameDeck` (`l6.1`), `outCount`, `embCount_eq_sum_embInCount_mul_outCount`
  (`l6.2`), `isModule_and_outCount_eq` (`l6.3`(a)), `embInCount_eq_of_sameDeck_of_isModule`
  (`l6.3`(b)), `iso_of_sameDeck_of_isModule` (`t6.4`).
* Section 9.2 (`Ulam_s_conjecture________________.tex:1279-1291`):
  `card_iso_of_regular_of_cards_iso` (`l9.2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2611_13728

open SimpleGraph

section Embeddings

variable {W V V' : Type*}

/-- The number `emb(F, G)` of induced graph embeddings `F ↪g G`. -/
noncomputable def embCount (F : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  Nat.card (F ↪g G)

/-- Definitional unfolding lemma for `embCount`. -/
theorem embCount_def (F : SimpleGraph W) (G : SimpleGraph V) :
    embCount F G = Nat.card (F ↪g G) := rfl

/-- The number `emb_X(F, G)` of induced graph embeddings `F ↪g G` whose range lies in `X`. -/
noncomputable def embInCount (F : SimpleGraph W) (G : SimpleGraph V) (X : Set V) : ℕ :=
  Nat.card {f : F ↪g G // Set.range f ⊆ X}

/-- Definitional unfolding lemma for `embInCount`. -/
theorem embInCount_def (F : SimpleGraph W) (G : SimpleGraph V) (X : Set V) :
    embInCount F G X = Nat.card {f : F ↪g G // Set.range f ⊆ X} := rfl

/-- Graph isomorphisms on the target preserve embedding counts `embCount`. -/
theorem embCount_eq_of_iso {F : SimpleGraph W} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : embCount F G = embCount F G' := by
  refine Nat.card_congr ⟨fun f => e.toEmbedding.comp f, fun g => e.symm.toEmbedding.comp g,
    fun f => ?_, fun g => ?_⟩
  · ext w; simp
  · ext w; simp

/-- Graph isomorphisms on the source preserve restricted embedding counts `embInCount`. -/
theorem embInCount_eq_of_iso_left {W' : Type*} {F : SimpleGraph W} {F' : SimpleGraph W'}
    (e : F ≃g F') (G : SimpleGraph V) (X : Set V) :
    embInCount F G X = embInCount F' G X := by
  refine Nat.card_congr
    ⟨fun ⟨f, hf⟩ => ⟨f.comp e.symm.toEmbedding, by
        rintro _ ⟨w', rfl⟩; exact hf ⟨e.symm w', rfl⟩⟩,
     fun ⟨g, hg⟩ => ⟨g.comp e.toEmbedding, by
        rintro _ ⟨w, rfl⟩; exact hg ⟨e w, rfl⟩⟩,
     fun ⟨f, _⟩ => Subtype.ext (by ext w; simp),
     fun ⟨g, _⟩ => Subtype.ext (by ext w'; simp)⟩

/-- `embInCount` into `Set.univ` equals `embCount`. -/
@[simp] theorem embInCount_univ (F : SimpleGraph W) (G : SimpleGraph V) :
    embInCount F G Set.univ = embCount F G :=
  Nat.card_congr ⟨fun ⟨f, _⟩ => f, fun f => ⟨f, Set.subset_univ _⟩,
    fun ⟨_, _⟩ => rfl, fun _ => rfl⟩

private def embCardEquiv (F : SimpleGraph W) (G : SimpleGraph V) (v : V) :
    (F ↪g card G v) ≃ {f : F ↪g G // v ∉ Set.range f} where
  toFun g := ⟨(Embedding.induce {x : V | x ≠ v}).comp g, by
    rintro ⟨w, hw⟩; exact (g w).2 hw⟩
  invFun f :=
    { toFun := fun w => ⟨f.1 w, fun h => f.2 ⟨w, h⟩⟩
      inj' := fun w₁ w₂ h => f.1.injective (congrArg Subtype.val h)
      map_rel_iff' := f.1.map_rel_iff }
  left_inv g := by ext w; rfl
  right_inv f := by ext w; rfl

/-- Double-counting identity for embeddings into vertex-deleted cards:
`(|V| - |W|) * emb(F, G) = ∑ v : V, emb(F, G - v)`. -/
theorem sum_embCount_card [Fintype W] [Fintype V] (F : SimpleGraph W) (G : SimpleGraph V) :
    (Fintype.card V - Fintype.card W) * embCount F G = ∑ v : V, embCount F (card G v) := by
  classical
  have : Finite (F ↪g G) :=
    Finite.of_injective (DFunLike.coe : (F ↪g G) → W → V) DFunLike.coe_injective
  let _instF : Fintype (F ↪g G) := Fintype.ofFinite (F ↪g G)
  have hcard_v : ∀ v : V, embCount F (card G v) =
      ∑ f : F ↪g G, if v ∉ Set.range f then 1 else 0 := by
    intro v
    rw [embCount_def, Nat.card_congr (embCardEquiv F G v), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.card_filter]
  simp_rw [hcard_v]
  rw [Finset.sum_comm]
  have hcard_f : ∀ f : F ↪g G,
      (∑ v : V, if v ∉ Set.range f then (1 : ℕ) else 0) =
        Fintype.card V - Fintype.card W := by
    intro f
    have hset : (Finset.univ.filter fun v : V => v ∉ Set.range f) =
        Finset.univ \ (Finset.univ.image f) := by
      ext v
      simp [Finset.mem_sdiff, Finset.mem_image]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hset,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  simp_rw [hcard_f, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [embCount_def, Nat.card_eq_fintype_card, mul_comm]

/-- If `G ~ K` and `|W| < |V|`, then `emb(F, G) = emb(F, K)`. -/
theorem embCount_eq_of_sameDeck [Fintype W] [Fintype V] {G K : SimpleGraph V}
    (hsim : SameDeck G K) (F : SimpleGraph W) (hlt : Fintype.card W < Fintype.card V) :
    embCount F G = embCount F K := by
  obtain ⟨σ, hσ⟩ := hsim
  have hsumG := sum_embCount_card F G
  have hsumK := sum_embCount_card F K
  have hcards : ∑ v : V, embCount F (card G v) = ∑ v : V, embCount F (card K v) := by
    calc ∑ v : V, embCount F (card G v)
        = ∑ v : V, embCount F (card K (σ v)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          obtain ⟨e⟩ := hσ v
          exact embCount_eq_of_iso e
      _ = ∑ v : V, embCount F (card K v) := Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [← hsumG, ← hsumK] at hcards
  exact Nat.eq_of_mul_eq_mul_left (by omega) hcards

end Embeddings

section ModularDecomposition

/-- The count `out(S; G)` of induced embeddings of `F[W \ S]` into `G[V \ B]` that respect
adjacency from every vertex of `B` according to `F` across `(S, W \ S)`. -/
noncomputable def outCount {W V : Type*} (F : SimpleGraph W) (G : SimpleGraph V)
    (B : Set V) (S : Set W) : ℕ :=
  Nat.card {g : F.induce {c : W | c ∉ S} ↪g G.induce Bᶜ //
    ∀ a ∈ S, ∀ c : {c : W // c ∉ S}, ∀ b ∈ B, (G.Adj (g c).1 b ↔ F.Adj a c.1)}

/-- Definitional unfolding lemma for `outCount`. -/
theorem outCount_def {W V : Type*} (F : SimpleGraph W) (G : SimpleGraph V)
    (B : Set V) (S : Set W) :
    outCount F G B S = Nat.card {g : F.induce {c : W | c ∉ S} ↪g G.induce Bᶜ //
      ∀ a ∈ S, ∀ c : {c : W // c ∉ S}, ∀ b ∈ B, (G.Adj (g c).1 b ↔ F.Adj a c.1)} :=
  rfl

/-- When `S = Set.univ`, `W \ S` is empty so `out(Set.univ; G) = 1`. -/
@[simp] theorem outCount_univ {W V : Type*} (F : SimpleGraph W) (G : SimpleGraph V)
    (B : Set V) : outCount F G B Set.univ = 1 := by
  have : IsEmpty {c : W // c ∉ (Set.univ : Set W)} :=
    ⟨fun ⟨_, hc⟩ => hc (Set.mem_univ _)⟩
  let _instU : Unique {g : F.induce {c : W | c ∉ (Set.univ : Set W)} ↪g G.induce Bᶜ //
      ∀ a ∈ (Set.univ : Set W), ∀ c : {c : W // c ∉ (Set.univ : Set W)},
        ∀ b ∈ B, (G.Adj (g c).1 b ↔ F.Adj a c.1)} :=
    ⟨⟨⟨{ toFun := isEmptyElim, inj' := isEmptyElim,
         map_rel_iff' := fun {a} => isEmptyElim a },
        fun _ _ c => isEmptyElim c⟩⟩,
     fun ⟨g, _⟩ => Subtype.ext (by ext c; exact isEmptyElim c)⟩
  rw [outCount_def, Nat.card_unique]

private noncomputable def embFiberEquiv {W V : Type*} [Fintype W] (F : SimpleGraph W)
    {G : SimpleGraph V} {B : Set V} (hmod : G.IsModule B) (S : Finset W) :
    {f : F ↪g G // (let _ := Classical.propDecidable;
        Finset.univ.filter (fun w : W => f w ∈ B) = S)} ≃
      {f₁ : F.induce (S : Set W) ↪g G // Set.range f₁ ⊆ B} ×
      {f₂ : F.induce {c : W | c ∉ (S : Set W)} ↪g G.induce Bᶜ //
        ∀ a ∈ (S : Set W), ∀ c : {c : W // c ∉ (S : Set W)}, ∀ b ∈ B,
          (G.Adj (f₂ c).1 b ↔ F.Adj a c.1)} := by
  classical
  refine
    { toFun := fun ⟨f, hf⟩ =>
        have hiff : ∀ w : W, f w ∈ B ↔ w ∈ S := fun w => by
          simpa using Finset.ext_iff.mp hf w
        (⟨{ toFun := fun a => f a.1
            inj' := fun a₁ a₂ h => Subtype.ext (f.injective h)
            map_rel_iff' := f.map_adj_iff },
          by rintro _ ⟨a, rfl⟩; exact (hiff a.1).mpr a.2⟩,
         ⟨{ toFun := fun c => ⟨f c.1, fun hc => c.2 ((hiff c.1).mp hc)⟩
            inj' := fun c₁ c₂ h => Subtype.ext (f.injective (congrArg Subtype.val h))
            map_rel_iff' := f.map_adj_iff },
          fun a ha c b hb => by
            have hfa : f a ∈ B := (hiff a).mpr ha
            have hfc : f c.1 ∉ B := fun hc => c.2 ((hiff c.1).mp hc)
            exact (hmod.adj_iff hfc hb hfa).trans ((G.adj_comm _ _).trans f.map_adj_iff)⟩)
      invFun := fun ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ =>
        ⟨{ toFun := fun w => if hw : w ∈ S then f₁ ⟨w, hw⟩ else (f₂ ⟨w, hw⟩).1
           inj' := fun w₁ w₂ h => by
             by_cases hw₁ : w₁ ∈ S <;> by_cases hw₂ : w₂ ∈ S
             · simp only [hw₁, hw₂, ↓reduceDIte] at h
               exact congrArg Subtype.val (f₁.injective h)
             · simp only [hw₁, hw₂, ↓reduceDIte] at h
               exact absurd (h ▸ hf₁ ⟨⟨w₁, hw₁⟩, rfl⟩) (f₂ ⟨w₂, hw₂⟩).2
             · simp only [hw₁, hw₂, ↓reduceDIte] at h
               have hmem := hf₁ ⟨⟨w₂, hw₂⟩, rfl⟩
               exact absurd (h.symm ▸ hmem) (f₂ ⟨w₁, hw₁⟩).2
             · simp only [hw₁, hw₂, ↓reduceDIte] at h
               exact congrArg Subtype.val (f₂.injective (Subtype.ext h))
           map_rel_iff' := fun {u v} => by
             change G.Adj (if hu : u ∈ S then f₁ ⟨u, hu⟩ else (f₂ ⟨u, hu⟩).1)
                 (if hv : v ∈ S then f₁ ⟨v, hv⟩ else (f₂ ⟨v, hv⟩).1) ↔ F.Adj u v
             by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
             · simp only [hu, hv, ↓reduceDIte]
               exact f₁.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)
             · simp only [hu, hv, ↓reduceDIte]
               exact (G.adj_comm _ _).trans
                 (hf₂ u hu ⟨v, hv⟩ (f₁ ⟨u, hu⟩) (hf₁ ⟨⟨u, hu⟩, rfl⟩))
             · simp only [hu, hv, ↓reduceDIte]
               have hadj :=
                 hf₂ v hv ⟨u, hu⟩ (f₁ ⟨v, hv⟩) (hf₁ ⟨⟨v, hv⟩, rfl⟩)
               exact hadj.trans (F.adj_comm _ _)
             · simp only [hu, hv, ↓reduceDIte]
               exact f₂.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) },
         by
           ext w
           simp only [Finset.mem_filter, Finset.mem_univ, true_and]
           change (if hw : w ∈ S then f₁ ⟨w, hw⟩ else (f₂ ⟨w, hw⟩).1) ∈ B ↔
             w ∈ S
           split_ifs with hw
           · exact iff_of_true (hf₁ ⟨⟨w, hw⟩, rfl⟩) hw
           · exact iff_of_false (f₂ ⟨w, hw⟩).2 hw⟩
      left_inv := fun ⟨f, hf⟩ => Subtype.ext (by
        ext w
        change (if hw : w ∈ S then f w else f w) = f w
        split_ifs <;> rfl)
      right_inv := fun ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ => Prod.ext
        (Subtype.ext (by
          ext ⟨w, hw⟩
          change (if hw' : w ∈ S then f₁ ⟨w, hw'⟩ else (f₂ ⟨w, hw'⟩).1) =
            f₁ ⟨w, hw⟩
          split_ifs with hw'
          · rfl
          · exact absurd hw hw'))
        (Subtype.ext (by
          ext ⟨w, hw⟩
          change (if hw' : w ∈ S then f₁ ⟨w, hw'⟩ else (f₂ ⟨w, hw'⟩).1) =
            (f₂ ⟨w, hw⟩).1
          split_ifs with hw'
          · exact absurd hw' hw
          · rfl)) }

/-- Modular decomposition formula for induced embeddings: if `B` is a module of `G`, then
`emb(F, G) = ∑ S : Finset W, emb_B(F[S], G) * out(S; G)`. -/
theorem embCount_eq_sum_embInCount_mul_outCount {W V : Type*} [Fintype W] [Finite V]
    (F : SimpleGraph W) {G : SimpleGraph V} {B : Set V} (hmod : G.IsModule B) :
    embCount F G =
      ∑ S : Finset W, embInCount (F.induce (S : Set W)) G B * outCount F G B (S : Set W) := by
  classical
  let _instV : Fintype V := Fintype.ofFinite V
  have : Finite (F ↪g G) :=
    Finite.of_injective (DFunLike.coe : (F ↪g G) → W → V) DFunLike.coe_injective
  let _instF : Fintype (F ↪g G) := Fintype.ofFinite (F ↪g G)
  let φ : (F ↪g G) → Finset W := fun f => Finset.univ.filter (fun w : W => f w ∈ B)
  have hpart := Finset.card_eq_sum_card_fiberwise (f := φ)
    (s := (Finset.univ : Finset (F ↪g G))) (t := (Finset.univ : Finset (Finset W)))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← embCount_def] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hcongr := Nat.card_congr (embFiberEquiv F hmod S)
  rw [Nat.card_prod, ← embInCount_def, ← outCount_def] at hcongr
  exact hcongr

/-- If `B` is a module of `G` and `G, K` agree on all vertex pairs not both in `B`, then `B` is
also a module of `K` and `out(S; G) = out(S; K)` for every `F` and `S`. -/
theorem isModule_and_outCount_eq {V : Type*} {G K : SimpleGraph V} {B : Set V}
    (hmod : G.IsModule B)
    (hcoinc : ∀ x y, ¬ (x ∈ B ∧ y ∈ B) → (G.Adj x y ↔ K.Adj x y)) :
    K.IsModule B ∧
      ∀ {W : Type*} (F : SimpleGraph W) (S : Set W), outCount F G B S = outCount F K B S := by
  have hKmod : K.IsModule B := by
    intro x hx u v hu hv
    rw [← hcoinc x u (fun h => hx h.1), ← hcoinc x v (fun h => hx h.1)]
    exact hmod hx hu hv
  refine ⟨hKmod, fun F S => ?_⟩
  refine Nat.card_congr
    ⟨fun ⟨g, hg⟩ => ⟨⟨⟨fun c => g c, g.injective⟩, fun {a b} => by
        simpa [comap_adj, ← hcoinc (g a).1 (g b).1 (fun h => (g a).2 h.1)] using
          g.map_rel_iff (a := a) (b := b)⟩,
        fun a ha c b hb =>
          (hcoinc (g c).1 b (fun h => (g c).2 h.1)).symm.trans (hg a ha c b hb)⟩,
     fun ⟨g, hg⟩ => ⟨⟨⟨fun c => g c, g.injective⟩, fun {a b} => by
        simpa [comap_adj, hcoinc (g a).1 (g b).1 (fun h => (g a).2 h.1)] using
          g.map_rel_iff (a := a) (b := b)⟩,
        fun a ha c b hb =>
          (hcoinc (g c).1 b (fun h => (g c).2 h.1)).trans (hg a ha c b hb)⟩,
     fun ⟨g, _⟩ => Subtype.ext (by ext c; rfl),
     fun ⟨g, _⟩ => Subtype.ext (by ext c; rfl)⟩

private theorem embInCount_eq_aux {V : Type*} [Fintype V] {G K : SimpleGraph V} {B : Set V}
    (hsim : SameDeck G K) (hmod : G.IsModule B)
    (hcoinc : ∀ x y, ¬ (x ∈ B ∧ y ∈ B) → (G.Adj x y ↔ K.Adj x y)) :
    ∀ m : ℕ, ∀ {W : Type*} [Fintype W] (F : SimpleGraph W),
      Fintype.card W = m → m < Fintype.card V → embInCount F G B = embInCount F K B := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ F hm hlt
    subst hm
    have hKa := isModule_and_outCount_eq hmod hcoinc
    have hKmod : K.IsModule B := hKa.1
    have hout : ∀ S : Set W, outCount F G B S = outCount F K B S := hKa.2 F
    have hdecG := embCount_eq_sum_embInCount_mul_outCount F hmod
    have hdecK := embCount_eq_sum_embInCount_mul_outCount F hKmod
    have hemb : embCount F G = embCount F K := embCount_eq_of_sameDeck hsim F hlt
    have hsplitG := Finset.add_sum_erase (Finset.univ : Finset (Finset W))
      (fun S => embInCount (F.induce (S : Set W)) G B * outCount F G B (S : Set W))
      (Finset.mem_univ (Finset.univ : Finset W))
    have hsplitK := Finset.add_sum_erase (Finset.univ : Finset (Finset W))
      (fun S => embInCount (F.induce (S : Set W)) K B * outCount F K B (S : Set W))
      (Finset.mem_univ (Finset.univ : Finset W))
    have hin_univ : ∀ M : SimpleGraph V,
        embInCount (F.induce ((Finset.univ : Finset W) : Set W)) M B = embInCount F M B := by
      intro M
      have e : F.induce ((Finset.univ : Finset W) : Set W) ≃g F :=
        { toFun := Subtype.val
          invFun := fun w => ⟨w, by simp⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact embInCount_eq_of_iso_left e M B
    have hout_univ : ∀ M : SimpleGraph V,
        outCount F M B ((Finset.univ : Finset W) : Set W) = 1 := by
      intro M
      rw [Finset.coe_univ, outCount_univ]
    rw [hin_univ G, hout_univ G, mul_one] at hsplitG
    rw [hin_univ K, hout_univ K, mul_one] at hsplitK
    have hsum_eq :
        ∑ S ∈ Finset.univ.erase (Finset.univ : Finset W),
            embInCount (F.induce (S : Set W)) G B * outCount F G B (S : Set W) =
          ∑ S ∈ Finset.univ.erase (Finset.univ : Finset W),
            embInCount (F.induce (S : Set W)) K B * outCount F K B (S : Set W) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne : S ≠ Finset.univ := Finset.ne_of_mem_erase hS
      have hssub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
      have hcard_lt : Fintype.card ↥(S : Set W) < Fintype.card W := by
        have hcoe : Fintype.card ↥(S : Set W) = S.card := by
          simp [Fintype.card_subtype]
        rw [hcoe]
        simpa [Finset.card_univ] using Finset.card_lt_card hssub
      have hIH := ih (Fintype.card ↥(S : Set W)) hcard_lt (F.induce (S : Set W)) rfl
        (hcard_lt.trans hlt)
      rw [hIH, hout (S : Set W)]
    omega

/-- If `B` is a module of `G`, `G` and `K` agree on all vertex pairs not both in `B`, and
`G ~ K`, then `emb_B(F, G) = emb_B(F, K)` for every graph `F` on `W` with `|W| < |V|`. -/
theorem embInCount_eq_of_sameDeck_of_isModule {V : Type*} [Fintype V]
    {G K : SimpleGraph V} {B : Set V}
    (hsim : SameDeck G K) (hmod : G.IsModule B)
    (hcoinc : ∀ x y, ¬ (x ∈ B ∧ y ∈ B) → (G.Adj x y ↔ K.Adj x y))
    {W : Type*} [Fintype W] (F : SimpleGraph W) (hlt : Fintype.card W < Fintype.card V) :
    embInCount F G B = embInCount F K B :=
  embInCount_eq_aux hsim hmod hcoinc (Fintype.card W) F rfl hlt

/-- Modular reconstruction: if `G ~ K`, `B ⊊ V` is a proper module of `G`, and `G, K` agree on
all vertex pairs not contained in `B`, then `G ≅ K`. -/
theorem iso_of_sameDeck_of_isModule {V : Type*} [Finite V]
    {G K : SimpleGraph V} {B : Set V}
    (hsim : SameDeck G K) (hmod : G.IsModule B) (hne : B ≠ Set.univ)
    (hcoinc : ∀ x y, ¬ (x ∈ B ∧ y ∈ B) → (G.Adj x y ↔ K.Adj x y)) :
    Nonempty (G ≃g K) := by
  classical
  let _instV : Fintype V := Fintype.ofFinite V
  by_cases hB : B.Nonempty
  · have hcard_lt : Fintype.card ↥B < Fintype.card V := by
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ∉ B := by
        by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
      have hsub : B.toFinset ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro heq
        have : v₀ ∈ B.toFinset := heq ▸ Finset.mem_univ v₀
        exact hv₀ (Set.mem_toFinset.mp this)
      simpa [Set.toFinset_card] using Finset.card_lt_card hsub
    have hemb := embInCount_eq_of_sameDeck_of_isModule hsim hmod hcoinc (G.induce B) hcard_lt
    have hpos : 0 < embInCount (G.induce B) K B := by
      rw [← hemb, embInCount_def]
      have : Finite {f : G.induce B ↪g G // Set.range f ⊆ B} :=
        Finite.of_injective (fun f => (f.1 : ↥B → V))
          (fun a b h => Subtype.ext (DFunLike.coe_injective h))
      exact Nat.card_pos_iff.mpr
        ⟨⟨⟨Embedding.induce B, by rintro _ ⟨x, rfl⟩; exact x.2⟩⟩, inferInstance⟩
    have hne_K : Nonempty {f : G.induce B ↪g K // Set.range f ⊆ B} :=
      (Nat.card_pos_iff.mp hpos).1
    obtain ⟨f, hf⟩ := hne_K
    let φ : ↥B → ↥B := fun x => ⟨f x, hf ⟨x, rfl⟩⟩
    have hφ_inj : Function.Injective φ := fun a b h =>
      f.injective (congrArg Subtype.val h)
    have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, rfl⟩
    let eB : ↥B ≃ ↥B := Equiv.ofBijective φ hφ_bij
    have heB_val : ∀ x : ↥B, (eB x).1 = f x := fun _ => rfl
    refine ⟨{
      toEquiv :=
        { toFun := fun v => if hv : v ∈ B then (eB ⟨v, hv⟩).1 else v
          invFun := fun v => if hv : v ∈ B then (eB.symm ⟨v, hv⟩).1 else v
          left_inv := fun v => by
            by_cases hv : v ∈ B
            · have hv' : (eB ⟨v, hv⟩).1 ∈ B := (eB ⟨v, hv⟩).2
              simp [hv, hv']
            · simp [hv]
          right_inv := fun v => by
            by_cases hv : v ∈ B
            · have hv' : (eB.symm ⟨v, hv⟩).1 ∈ B := (eB.symm ⟨v, hv⟩).2
              simp [hv, hv']
            · simp [hv] }
      map_rel_iff' := fun {x y} => by
        by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
        · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, heB_val]
          exact f.map_adj_iff (v := ⟨x, hx⟩) (w := ⟨y, hy⟩)
        · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
          have h1 : K.Adj (eB ⟨x, hx⟩).1 y ↔ G.Adj (eB ⟨x, hx⟩).1 y :=
            (hcoinc _ _ (fun h => hy h.2)).symm
          have h2 : G.Adj (eB ⟨x, hx⟩).1 y ↔ G.Adj x y :=
            hmod.adj_iff_left hy (eB ⟨x, hx⟩).2 hx
          exact h1.trans h2
        · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
          have h1 : K.Adj x (eB ⟨y, hy⟩).1 ↔ G.Adj x (eB ⟨y, hy⟩).1 :=
            (hcoinc _ _ (fun h => hx h.1)).symm
          have h2 : G.Adj x (eB ⟨y, hy⟩).1 ↔ G.Adj x y :=
            hmod.adj_iff hx (eB ⟨y, hy⟩).2 hy
          exact h1.trans h2
        · simp only [Equiv.coe_fn_mk, hx, hy, ↓reduceDIte]
          exact (hcoinc x y (fun h => hx h.1)).symm }⟩
  · have hGK : G = K := by
      ext x y
      exact hcoinc x y (fun h => hB ⟨x, h.1⟩)
    subst hGK
    exact ⟨Iso.refl⟩

end ModularDecomposition

section RegularCards

private def cardIsoOfIso {V : Type*} {G H : SimpleGraph V} (π : G ≃g H) (v : V) :
    card G v ≃g card H (π v) where
  toEquiv :=
    { toFun := fun x => ⟨π x.1, fun h => x.2 (π.injective h)⟩
      invFun := fun y => ⟨π.symm y.1, fun h => y.2 (by simpa using congrArg π h)⟩
      left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
  map_rel_iff' := π.map_rel_iff

private theorem card_iso_of_eq_bot {V : Type*} [Finite V] (u v : V) :
    Nonempty (card (⊥ : SimpleGraph V) u ≃g card (⊥ : SimpleGraph V) v) := by
  classical
  let _instV : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card {x : V // x ≠ u} = Fintype.card {x : V // x ≠ v} := by
    simp [Fintype.card_subtype_compl]
  let e : {x : V // x ≠ u} ≃ {x : V // x ≠ v} := Fintype.equivOfCardEq hcard
  exact ⟨{ toEquiv := e, map_rel_iff' := by simp }⟩

private theorem card_iso_of_eq_top {V : Type*} [Finite V] (u v : V) :
    Nonempty (card (⊤ : SimpleGraph V) u ≃g card (⊤ : SimpleGraph V) v) := by
  classical
  let _instV : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card {x : V // x ≠ u} = Fintype.card {x : V // x ≠ v} := by
    simp [Fintype.card_subtype_compl]
  let e : {x : V // x ≠ u} ≃ {x : V // x ≠ v} := Fintype.equivOfCardEq hcard
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} => ?_ }⟩
  simp only [card_adj, top_adj, ne_eq]
  exact Subtype.val_injective.ne_iff.trans
    (e.injective.ne_iff.trans Subtype.val_injective.ne_iff.symm)

private theorem iso_of_card_iso_of_regular {V : Type*} [Fintype V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {m : ℕ} (hreg : ∀ x : V, F.degree x = m)
    {v w : V} (e : card F v ≃g card F w) :
    ∃ π : F ≃g F, π v = w := by
  classical
  have hdeg_card : ∀ x : {x : V // x ≠ v}, (card F w).degree (e x) = (card F v).degree x := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun y _ => e.symm y)
      (fun y hy => by
        rw [mem_neighborFinset] at hy ⊢
        simpa [e.symm_apply_apply] using e.symm.map_rel_iff.mpr hy)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun a ha => ⟨e a, by
        rw [mem_neighborFinset] at ha ⊢
        exact e.map_rel_iff.mpr ha, e.symm_apply_apply a⟩)
  have hadj_vw : ∀ x : {x : V // x ≠ v}, F.Adj (e x).1 w ↔ F.Adj x.1 v := by
    intro x
    have hx := card_degree_add_ite F v x
    have hy := card_degree_add_ite F w (e x)
    rw [hdeg_card x, hreg (e x).1] at hy
    rw [hreg x.1] at hx
    by_cases h1 : F.Adj (e x).1 w <;> by_cases h2 : F.Adj x.1 v
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · simp only [h1, ↓reduceIte] at hy; simp only [h2, ↓reduceIte] at hx; omega
    · simp only [h1, ↓reduceIte] at hy; simp only [h2, ↓reduceIte] at hx; omega
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  refine ⟨{
    toEquiv :=
      { toFun := fun x => if hx : x = v then w else (e ⟨x, hx⟩).1
        invFun := fun y => if hy : y = w then v else (e.symm ⟨y, hy⟩).1
        left_inv := fun x => by
          by_cases hx : x = v
          · subst hx; simp
          · have hne : (e ⟨x, hx⟩).1 ≠ w := (e ⟨x, hx⟩).2
            simp [hx, hne]
        right_inv := fun y => by
          by_cases hy : y = w
          · subst hy; simp
          · have hne : (e.symm ⟨y, hy⟩).1 ≠ v := (e.symm ⟨y, hy⟩).2
            simp [hy, hne] }
    map_rel_iff' := fun {a b} => by
      by_cases ha : a = v <;> by_cases hb : b = v
      · subst ha hb; simp [SimpleGraph.irrefl]
      · subst ha
        simp only [Equiv.coe_fn_mk, hb, ↓reduceDIte]
        rw [F.adj_comm w (e ⟨b, hb⟩).1, F.adj_comm a b]
        exact hadj_vw ⟨b, hb⟩
      · subst hb
        simp only [Equiv.coe_fn_mk, ha, ↓reduceDIte]
        exact hadj_vw ⟨a, ha⟩
      · simp only [Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]
        exact e.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) }, by simp⟩

/-- If `F` is `m`-regular and all cards `F - v` for `v ≠ r` are pairwise isomorphic, then
`F - r` is also isomorphic to every card `F - v`. -/
theorem card_iso_of_regular_of_cards_iso {V : Type*} [Fintype V] {F : SimpleGraph V}
    [DecidableRel F.Adj] (m : ℕ) (hreg : ∀ v : V, F.degree v = m) (r : V)
    (hcards : ∀ v w : V, v ≠ r → w ≠ r → Nonempty (card F v ≃g card F w)) :
    ∀ v : V, Nonempty (card F r ≃g card F v) := by
  classical
  by_cases hm : m = 0
  · subst hm
    have hbot : F = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have h0 : F.degree u = 0 := hreg u
      have hpos : 0 < F.degree u := by
        rw [← card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨v, (mem_neighborFinset F u v).mpr huv⟩
      omega
    subst hbot
    exact fun v => card_iso_of_eq_bot r v
  · by_contra hnot
    push Not at hnot
    obtain ⟨u₀, hu₀⟩ := hnot
    have hfix : ∀ π : F ≃g F, π r = r := by
      intro π
      by_contra hne
      have he1 : Nonempty (card F r ≃g card F (π r)) := ⟨cardIsoOfIso π r⟩
      have hur : u₀ ≠ r := fun h => hu₀.elim (h ▸ Iso.refl)
      obtain ⟨e1⟩ := he1
      obtain ⟨e2⟩ := hcards (π r) u₀ hne hur
      exact hu₀.elim (e1.trans e2)
    have hadj_const : ∀ v w : V, v ≠ r → w ≠ r → (F.Adj r v ↔ F.Adj r w) := by
      intro v w hv hw
      obtain ⟨e⟩ := hcards v w hv hw
      obtain ⟨π, hπv⟩ := iso_of_card_iso_of_regular hreg e
      have hπr := hfix π
      have hmap := π.map_adj_iff (v := r) (w := v)
      rw [hπr, hπv] at hmap
      exact hmap.symm
    have hno_all : ¬ ∀ v : V, v ≠ r → F.Adj r v := by
      intro hall
      have hdeg_r : F.degree r = Fintype.card V - 1 := by
        rw [← card_neighborFinset_eq_degree]
        have hnf : F.neighborFinset r = Finset.univ.erase r := by
          ext v
          simp only [mem_neighborFinset, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
          exact ⟨fun h => (F.ne_of_adj h).symm, hall v⟩
        rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      have htop : F = ⊤ := by
        ext x y
        simp only [top_adj]
        refine ⟨fun h => F.ne_of_adj h, fun hne => ?_⟩
        have hdeg_x : F.degree x = Fintype.card V - 1 :=
          (hreg x).trans ((hreg r).symm.trans hdeg_r)
        have hnf : F.neighborFinset x = Finset.univ.erase x :=
          Finset.eq_of_subset_of_card_le
            (fun z hz => Finset.mem_erase.mpr
              ⟨(F.ne_of_adj ((mem_neighborFinset F x z).mp hz)).symm, Finset.mem_univ z⟩)
            (by
              rw [card_neighborFinset_eq_degree, hdeg_x,
                Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ])
        have hy : y ∈ F.neighborFinset x :=
          hnf.symm ▸ Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩
        exact (mem_neighborFinset F x y).mp hy
      subst htop
      obtain ⟨etop⟩ := card_iso_of_eq_top r u₀
      exact hu₀.elim etop
    have hnone : ∀ v : V, v ≠ r → ¬ F.Adj r v := by
      by_contra hex
      push Not at hex
      obtain ⟨v₀, hv₀, hadj₀⟩ := hex
      exact hno_all fun w hw => (hadj_const v₀ w hv₀ hw).mp hadj₀
    have hdeg_r : F.degree r = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hadj := (mem_neighborFinset F r v).mp hv
      exact hnone v (F.ne_of_adj hadj).symm hadj
    have hm0 := (hreg r).symm.trans hdeg_r
    exact hm hm0

end RegularCards

section NonVacuity

private def path3Card0Iso2 : card (pathGraph 3) 0 ≃g card (pathGraph 3) 2 where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨match x with | 0 => 0 | 1 => 0 | 2 => 1,
         by revert hx; fin_cases x <;> decide⟩
      invFun := fun ⟨y, hy⟩ =>
        ⟨match y with | 0 => 1 | 1 => 2 | 2 => 2,
         by revert hy; fin_cases y <;> decide⟩
      left_inv := fun ⟨x, hx⟩ => by revert hx; fin_cases x <;> decide
      right_inv := fun ⟨y, hy⟩ => by revert hy; fin_cases y <;> decide }
  map_rel_iff' := fun {a b} => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    revert ha hb
    fin_cases a <;> fin_cases b <;> decide

private theorem path3_card0_not_iso_card1 :
    IsEmpty (card (pathGraph 3) 0 ≃g card (pathGraph 3) 1) := by
  refine ⟨fun e => ?_⟩
  have hadj : (card (pathGraph 3) 0).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by decide
  have hadj' := e.map_rel_iff.mpr hadj
  have hno : ∀ x y : {x : Fin 3 // x ≠ 1}, ¬ (card (pathGraph 3) 1).Adj x y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    revert hx hy
    fin_cases x <;> fin_cases y <;> decide
  exact hno (e ⟨1, by decide⟩) (e ⟨2, by decide⟩) hadj'

/-- Non-vacuity witness: `pathGraph 3` has `cardTypeCount (pathGraph 3) = 2`. -/
theorem cardTypeCount_pathGraph_three : cardTypeCount (pathGraph 3) = 2 := by
  classical
  have hrel02 : (cardIsoSetoid (pathGraph 3)).r 0 2 := ⟨path3Card0Iso2⟩
  have hn01 : ¬ (cardIsoSetoid (pathGraph 3)).r 0 1 := fun ⟨e⟩ =>
    path3_card0_not_iso_card1.false e
  have hn21 : ¬ (cardIsoSetoid (pathGraph 3)).r 2 1 := fun ⟨e⟩ =>
    hn01 ⟨path3Card0Iso2.trans e⟩
  let f : Quotient (cardIsoSetoid (pathGraph 3)) → Bool :=
    Quotient.lift (fun i : Fin 3 => decide (i ≠ 1)) fun a b hab => by
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hn01 hab)
      · rfl
      · exact False.elim (hn01 ((cardIsoSetoid (pathGraph 3)).symm hab))
      · rfl
      · exact False.elim (hn21 ((cardIsoSetoid (pathGraph 3)).symm hab))
      · rfl
      · exact False.elim (hn21 hab)
      · rfl
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ heq => ?_, fun b => ?_⟩
    · refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) heq
      fin_cases a <;> fin_cases b
      · rfl
      · simp [f] at hab
      · exact Quotient.sound hrel02
      · simp [f] at hab
      · rfl
      · simp [f] at hab
      · exact Quotient.sound ⟨path3Card0Iso2.symm⟩
      · simp [f] at hab
      · rfl
    · cases b
      · exact ⟨Quotient.mk _ 1, rfl⟩
      · exact ⟨Quotient.mk _ 0, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).trans
    (Nat.card_eq_fintype_card.trans Fintype.card_bool)

/-- Non-vacuity witness for modular reconstruction (`iso_of_sameDeck_of_isModule`): `{0, 2}`
is a proper nonempty module of `cycleGraph 4`, and any `K` with `SameDeck (cycleGraph 4) K`
agreeing outside `{0, 2}` is isomorphic to `cycleGraph 4`. -/
theorem cycleGraph_four_module_reconstructs {K : SimpleGraph (Fin 4)}
    (hsim : SameDeck (cycleGraph 4) K)
    (hcoinc : ∀ x y : Fin 4,
      ¬ (x ∈ ({0, 2} : Set (Fin 4)) ∧ y ∈ ({0, 2} : Set (Fin 4))) →
      ((cycleGraph 4).Adj x y ↔ K.Adj x y)) :
    Nonempty (cycleGraph 4 ≃g K) :=
  iso_of_sameDeck_of_isModule hsim isModule_cycleGraph_four_pair
    (fun h => by
      have h1 : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := h ▸ Set.mem_univ 1
      simp at h1)
    hcoinc

/-- Non-vacuity witness for regular-card reconstruction (`card_iso_of_regular_of_cards_iso`):
`cycleGraph 4` is `2`-regular and all its cards are pairwise isomorphic. -/
theorem cycleGraph_four_regular_cards_iso (v : Fin 4) :
    Nonempty (card (cycleGraph 4) 0 ≃g card (cycleGraph 4) v) := by
  refine card_iso_of_regular_of_cards_iso 2 (fun x => by fin_cases x <;> decide) 0
    (fun a b _ _ => ?_) v
  have hiso : ∀ w : Fin 4, Nonempty (card (cycleGraph 4) 0 ≃g card (cycleGraph 4) w) := by
    intro w
    let rot : cycleGraph 4 ≃g cycleGraph 4 :=
      { toFun := fun x => x + w
        invFun := fun x => x - w
        left_inv := fun x => add_sub_cancel_right x w
        right_inv := fun x => sub_add_cancel x w
        map_rel_iff' := fun {x y} => by
          fin_cases x <;> fin_cases y <;> fin_cases w <;> decide }
    have h0 : rot 0 = w := zero_add w
    rw [← h0]
    exact ⟨cardIsoOfIso rot 0⟩
  obtain ⟨e₁⟩ := hiso a
  obtain ⟨e₂⟩ := hiso b
  exact ⟨e₁.symm.trans e₂⟩

end NonVacuity

end Papers.arxiv_2611_13728
