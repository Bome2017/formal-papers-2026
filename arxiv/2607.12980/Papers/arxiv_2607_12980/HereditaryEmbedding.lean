module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Papers.arxiv_2607_12980.PosetConstruction
public import Papers.arxiv_2607_12980.RegularPairEmbedding

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_12980.RefinedRegularity

/-!
# Hereditary Induced Embedding and Net-Graph Freeness

This module formalizes the Alon–Balogh–Bollobás–Morris hereditary induced embedding lemma
(Lemma 3.2), the 6-vertex net graph $F$ (Figure 1), Gilmore–Hoffman $F$-freeness of poset
comparability graphs, and the existence of an induced copy of $F$ in any regular triple of medium
density (Corollary 3.3) from Section 3 of *Even smaller universal posets* (`arXiv:2607.12980` by
József Balogh, Ramon I. Garcia, and Marcelo Sales), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_12980.netGraphF`, `Papers.arxiv_2607_12980.netAdjBool`: the 6-vertex
  net graph $F$ (triangle `{0, 1, 2}` with pendant edges `0 ~ 3`, `1 ~ 4`, `2 ~ 5`).
* `Papers.arxiv_2607_12980.comparabilityGraph_netGraphF_free`,
  `Papers.arxiv_2607_12980.comparabilityGraph_netGraphF_free_poset`: poset comparability
  graphs contain no induced copy of `netGraphF`.
* `Papers.arxiv_2607_12980.exists_induced_of_hereditary_regular_ge`,
  `Papers.arxiv_2607_12980.exists_induced_of_hereditary_regular`: Lemma 3.2.
* `Papers.arxiv_2607_12980.netGraphF_inHereditaryClass`: `netGraphF` lies in
  $\mathcal{H}(a, b)$ whenever `a + b = 3`.
* `Papers.arxiv_2607_12980.exists_induced_netGraphF_of_regular`: Corollary 3.3.

## Source correspondence

Labels refer to `EvenSmallerUniversalPosets.tex`
(`arXiv:2607.12980`):
* `\label{lem: regularity and hereditary}`: `exists_induced_of_hereditary_regular_ge`,
  `exists_induced_of_hereditary_regular`.
* Figure 1 & lines 405–409: `netGraphF`,
  `comparabilityGraph_netGraphF_free`, `comparabilityGraph_netGraphF_free_poset`.
* `\label{cor:triangle-free}`: `netGraphF_inHereditaryClass`,
  `exists_induced_netGraphF_of_regular`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_12980

/-! ### The 6-Vertex Net Graph $F$ and Comparability-Graph Freeness -/

/-- Boolean adjacency matrix for the 6-vertex net graph $F$: triangle `{0, 1, 2}` with pendant
edges `0 ~ 3`, `1 ~ 4`, and `2 ~ 5`. -/
@[expose] def netAdjBool : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 0 | 0, 2 => true
  | 0, 3 | 3, 0 => true
  | 1, 4 | 4, 1 => true
  | 2, 5 | 5, 2 => true
  | _, _ => false

/-- The 6-vertex net graph $F$ consisting of a triangle `{0, 1, 2}` together with three pendant
vertices `3, 4, 5` attached to `0, 1, 2` respectively. -/
def netGraphF : SimpleGraph (Fin 6) where
  Adj i j := netAdjBool i j = true
  symm := ⟨fun i j ↦ by revert i j; decide⟩
  loopless := ⟨fun i ↦ by revert i; decide⟩

/-- Characterization of adjacency in `netGraphF`. -/
@[simp, grind =]
lemma netGraphF_adj (i j : Fin 6) : netGraphF.Adj i j ↔ netAdjBool i j = true :=
  Iff.rfl

@[instance_reducible]
private def instDecidableRelNetGraphFAdj : DecidableRel netGraphF.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (netAdjBool i j = true))

attribute [local instance] instDecidableRelNetGraphFAdj

/-- Any graph satisfying the comparability-graph adjacency condition of a partial order `P`
contains no induced copy of `netGraphF`. -/
theorem comparabilityGraph_netGraphF_free {P : Type*} [PartialOrder P]
    (G : SimpleGraph P) (hG : ∀ x y : P, G.Adj x y ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x)) :
    IsEmpty (netGraphF ↪g G) := by
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ i j : Fin 6, netGraphF.Adj i j ↔ f i ≠ f j ∧ (f i ≤ f j ∨ f j ≤ f i) :=
    fun i j ↦ by rw [← hG, f.map_rel_iff]
  have hmid : ∀ a b c d : Fin 6,
      netGraphF.Adj a d → ¬ netGraphF.Adj b d → ¬ netGraphF.Adj c d →
      f b ≤ f a → f a ≤ f c → False := by
    intro a b c d had hbd hcd hba hac
    obtain ⟨hne, hle | hge⟩ := (hadj a d).1 had
    · exact hbd ((hadj b d).2 ⟨fun h ↦ hne (le_antisymm hle (h ▸ hba)), Or.inl (hba.trans hle)⟩)
    · exact hcd ((hadj c d).2 ⟨fun h ↦ hne (le_antisymm (h ▸ hac) hge), Or.inr (hge.trans hac)⟩)
  obtain ⟨_, h01 | h10⟩ := (hadj 0 1).1 (by decide)
  · obtain ⟨_, h12 | h21⟩ := (hadj 1 2).1 (by decide)
    · exact hmid 1 0 2 4 (by decide) (by decide) (by decide) h01 h12
    · obtain ⟨_, h02 | h20⟩ := (hadj 0 2).1 (by decide)
      · exact hmid 2 0 1 5 (by decide) (by decide) (by decide) h02 h21
      · exact hmid 0 2 1 3 (by decide) (by decide) (by decide) h20 h01
  · obtain ⟨_, h02 | h20⟩ := (hadj 0 2).1 (by decide)
    · exact hmid 0 1 2 3 (by decide) (by decide) (by decide) h10 h02
    · obtain ⟨_, h12 | h21⟩ := (hadj 1 2).1 (by decide)
      · exact hmid 2 1 0 5 (by decide) (by decide) (by decide) h12 h20
      · exact hmid 1 2 0 4 (by decide) (by decide) (by decide) h21 h10

/-- The comparability graph `comparabilityGraph P` of any partial order `P` contains no induced
copy of `netGraphF`. -/
theorem comparabilityGraph_netGraphF_free_poset (P : Type*) [PartialOrder P] :
    IsEmpty (netGraphF ↪g comparabilityGraph P) :=
  comparabilityGraph_netGraphF_free (comparabilityGraph P) comparabilityGraph_adj

/-! ### Hereditary Induced Embedding Lemma (Lemma 3.2) -/

/-- Extract `m₁` pairwise disjoint, `ε_in`-regular subparts inside a single part `A` of size
at least `max M_in (2 * M_in * N_req)` such that all pairwise densities among the `m₁` subparts
lie either above `γ` (`isClq = true`) or below `1 - γ` (`isClq = false`). -/
private lemma extract_monochromatic_regular_subparts.{u} {V : Type u} (G : SimpleGraph V)
    [DecidableRel G.Adj] {m₁ M_in N_req : ℕ} {ε_in γ c_sub : ℝ}
    (hM_in_pos : 1 ≤ M_in) (hε_in_half : ε_in ≤ 1 / 2)
    (hγ_half : γ ≤ 1 / 2) (hc_def : c_sub = 1 / (2 * (M_in : ℝ)))
    (hR_eps : 2 * (erdosSzekeresBound m₁ m₁ : ℝ) ^ 2 * ε_in < 1)
    (hM_in : ∀ {W_ty : Type u} [Fintype W_ty] [DecidableEq W_ty] (H : SimpleGraph W_ty)
        [DecidableRel H.Adj],
      M_in ≤ Fintype.card W_ty →
      ∀ (W : Fin 1 → Finset W_ty),
        (Pairwise fun a b ↦ Disjoint (W a) (W b)) →
        Finset.univ.biUnion W = Finset.univ →
        ∃ P : RegularPartition H ε_in,
          max (2 * erdosSzekeresBound m₁ m₁ ^ 2) 1 ≤ P.t ∧ P.t ≤ M_in ∧
          ∃ ω : Fin P.t → Fin 1, ∀ i : Fin P.t, P.part i ⊆ W (ω i))
    {A : Finset V} (hA_card : max M_in (2 * M_in * N_req) ≤ #A) :
    ∃ (Q : Fin m₁ → Finset V) (isClq : Bool),
      (∀ u : Fin m₁, Q u ⊆ A ∧ N_req ≤ #(Q u) ∧ c_sub * (#A : ℝ) ≤ #(Q u)) ∧
      (Pairwise fun u v : Fin m₁ ↦ Disjoint (Q u) (Q v)) ∧
      (∀ u v : Fin m₁, u ≠ v →
        G.IsUniform ε_in (Q u) (Q v) ∧
        (isClq = true → γ ≤ (G.edgeDensity (Q u) (Q v) : ℝ)) ∧
        (isClq = false → (G.edgeDensity (Q u) (Q v) : ℝ) ≤ 1 - γ)) := by
  classical
  let R := erdosSzekeresBound m₁ m₁
  have hR_pos : 1 ≤ R := erdosSzekeresBound_pos m₁ m₁
  let αi := {x : V // x ∈ A}
  let Gi : SimpleGraph αi := G.induce (A : Set V)
  let embi : αi ↪ V := Function.Embedding.subtype _
  have hαi_card : Fintype.card αi = #A := Fintype.card_coe _
  obtain ⟨Pi, hPi_ge, hPi_le, _, _⟩ := hM_in Gi (hαi_card ▸ (le_max_left _ _).trans hA_card)
    (fun _ ↦ Finset.univ) (fun a b hab ↦ False.elim (hab (Subsingleton.elim a b))) (by simp)
  let BadPair : Fin Pi.t → Fin Pi.t → Prop :=
    fun p q ↦ p ≠ q ∧ ¬ Gi.IsUniform ε_in (Pi.part p) (Pi.part q)
  have hsparse :
      (#(Finset.univ.offDiag.filter fun p : Fin Pi.t × Fin Pi.t ↦ BadPair p.1 p.2) : ℝ) ≤
        ε_in * (Pi.t : ℝ) ^ 2 := by
    refine le_trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_)))
      Pi.irregular_pairs_le
    ext ⟨p, q⟩
    simp [BadPair, mem_offDiag]
  let instBad : DecidableRel BadPair := Classical.decRel BadPair
  obtain ⟨S_idx, hS_card, hS_reg⟩ := @exists_indep_of_sparse_offDiag Pi.t R BadPair instBad
    (fun _ _ h ↦ ⟨h.1.symm, fun hu ↦ h.2 hu.symm⟩) (fun _ h ↦ h.1 rfl) ε_in
    hR_pos ((le_max_left _ _).trans hPi_ge) hR_eps (by
      refine le_trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_))) hsparse
      ext ⟨p, q⟩; simp)
  let eS : Fin R ≃ S_idx := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let G_aux : SimpleGraph (Fin R) :=
    { Adj := fun a b ↦
        a ≠ b ∧ (1 / 2 : ℝ) ≤ (Gi.edgeDensity (Pi.part (eS a).1) (Pi.part (eS b).1) : ℝ)
      symm := ⟨fun a b h ↦ ⟨h.1.symm, by
        rw [SimpleGraph.edgeDensity_comm Gi]
        exact h.2⟩⟩
      loopless := ⟨fun a h ↦ h.1 rfl⟩ }
  have hmono : ∃ (T_sub : Finset (Fin R)) (isClq : Bool), #T_sub = m₁ ∧
      ∀ a ∈ T_sub, ∀ b ∈ T_sub, a ≠ b →
        (isClq = true →
          (1 / 2 : ℝ) ≤ (Gi.edgeDensity (Pi.part (eS a).1) (Pi.part (eS b).1) : ℝ)) ∧
        (isClq = false →
          (Gi.edgeDensity (Pi.part (eS a).1) (Pi.part (eS b).1) : ℝ) ≤ 1 / 2) := by
    rcases exists_isClique_or_isIndepSet G_aux (m₁ + m₁) m₁ m₁ rfl
        (A := (Finset.univ : Finset (Fin R))) (by simp [R]) with
      ⟨T_sub, _, hT_card, hT_clq⟩ | ⟨T_sub, _, hT_card, hT_ind⟩
    · exact ⟨T_sub, true, hT_card, fun a ha b hb hab ↦
        ⟨fun _ ↦ (hT_clq ha hb hab).2, fun h ↦ by simp at h⟩⟩
    · refine ⟨T_sub, false, hT_card, fun a ha b hb hab ↦
        ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩⟩
      by_contra hgt; push Not at hgt; exact hT_ind ha hb hab ⟨hab, hgt.le⟩
  obtain ⟨T_sub, isClq, hT_card, hT_dens⟩ := hmono
  let eT : Fin m₁ ≃ T_sub := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let idx : Fin m₁ → Fin Pi.t := fun u ↦ (eS (eT u).1).1
  have hidx_inj : Function.Injective idx := fun u v huv ↦
    eT.injective (Subtype.ext (eS.injective (Subtype.ext huv)))
  let Q : Fin m₁ → Finset V := fun u ↦ (Pi.part (idx u)).map embi
  have hpart_size : ∀ u : Fin m₁, N_req ≤ #(Q u) ∧ c_sub * (#A : ℝ) ≤ #(Q u) := by
    intro u
    have htot : #Pi.V0 + #(Finset.univ.biUnion Pi.part) = Fintype.card αi := by
      rw [← card_union_of_disjoint
          ((Finset.disjoint_biUnion_right _ _ _).2 fun p _ ↦ Pi.disj_V0 p),
        Pi.cover, Finset.card_univ]
    have hbi : #(Finset.univ.biUnion Pi.part) = Pi.t * #(Pi.part (idx u)) := by
      rw [card_biUnion (fun p _ q _ hpq ↦ Pi.pairwiseDisjoint hpq)]
      rw [Finset.sum_congr rfl fun p _ ↦ Pi.equitable p (idx u)]
      simp
    have hV0_le : (#Pi.V0 : ℝ) ≤ (1 / 2) * (#A : ℝ) := by
      have h1 := Pi.card_V0_le; rw [hαi_card] at h1; nlinarith [Nat.cast_nonneg (α := ℝ) #A]
    have hprod_ge : (1 / 2) * (#A : ℝ) ≤ (Pi.t : ℝ) * (#(Q u) : ℝ) := by
      have hnat : #Pi.V0 + Pi.t * #(Pi.part (idx u)) = #A := by
        rw [← hbi, htot, hαi_card]
      have hcast : (#Pi.V0 : ℝ) + (Pi.t : ℝ) * (#(Pi.part (idx u)) : ℝ) = (#A : ℝ) := by
        exact_mod_cast hnat
      rw [card_map embi]; linarith
    have hPit_le : (Pi.t : ℝ) ≤ (M_in : ℝ) := Nat.cast_le.2 hPi_le
    have hc_bound : c_sub * (#A : ℝ) ≤ (#(Q u) : ℝ) := by
      rw [hc_def, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) #(Q u)]
    have hn₀_ge : 2 * (M_in : ℝ) * (N_req : ℝ) ≤ (#A : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hA_card
    have hNreq_le : (N_req : ℝ) ≤ (#(Q u) : ℝ) := by
      have h1 : (N_req : ℝ) ≤ c_sub * (2 * (M_in : ℝ) * (N_req : ℝ)) := by
        rw [hc_def]; field_simp; rfl
      have h2 : c_sub * (2 * (M_in : ℝ) * (N_req : ℝ)) ≤ c_sub * (#A : ℝ) :=
        mul_le_mul_of_nonneg_left hn₀_ge (by rw [hc_def]; positivity)
      exact h1.trans (h2.trans hc_bound)
    exact ⟨Nat.cast_le.1 hNreq_le, hc_bound⟩
  refine ⟨Q, isClq, fun u ↦ ⟨fun x hx ↦ ?_, (hpart_size u).1, (hpart_size u).2⟩, ?_, ?_⟩
  · rcases mem_map.1 hx with ⟨y, _, rfl⟩; exact y.2
  · intro u v huv
    refine Finset.disjoint_left.2 fun x hxu hxv ↦ ?_
    rcases mem_map.1 hxu with ⟨y₁, hy₁, rfl⟩
    rcases mem_map.1 hxv with ⟨y₂, hy₂, heq⟩
    have hy : y₁ = y₂ := embi.injective heq.symm; subst hy
    exact Finset.disjoint_left.1 (Pi.pairwiseDisjoint (hidx_inj.ne huv)) hy₁ hy₂
  · intro u v huv
    have hunif_Gi : Gi.IsUniform ε_in (Pi.part (idx u)) (Pi.part (idx v)) := by
      by_contra hbad
      exact hS_reg (idx u) (eS (eT u).1).2 (idx v) (eS (eT v).1).2 ⟨hidx_inj.ne huv, hbad⟩
    have hunif_G :=
      (isUniform_induce_iff G (· ∈ A) (Pi.part (idx u)) (Pi.part (idx v))).1 hunif_Gi
    have hdens_eq : (Gi.edgeDensity (Pi.part (idx u)) (Pi.part (idx v)) : ℝ) =
        (G.edgeDensity (Q u) (Q v) : ℝ) := by
      exact_mod_cast edgeDensity_induce_eq G (· ∈ A) (Pi.part (idx u)) (Pi.part (idx v))
    obtain ⟨hclq_d, hind_d⟩ := hT_dens (eT u).1 (eT u).2 (eT v).1 (eT v).2
      (fun h ↦ huv (eT.injective (Subtype.ext h)))
    exact ⟨hunif_G, fun h ↦ by linarith [hclq_d h, hdens_eq],
      fun h ↦ by linarith [hind_d h, hdens_eq]⟩

/-- Induced embedding lemma for regular tuples of medium density, stated for parts of size at
least `n₀` (possibly unequal). -/
theorem exists_induced_of_hereditary_regular_ge.{u, v} {δ : ℝ} (hδ : 0 < δ) (m r : ℕ) :
    ∃ (ε₀ : ℝ) (n₀ : ℕ), 0 < ε₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ (part : Fin r → Finset V),
        (Pairwise fun i j ↦ Disjoint (part i) (part j)) →
        (∀ i : Fin r, n₀ ≤ #(part i)) →
        (∀ i j : Fin r, i ≠ j →
          G.IsUniform ε (part i) (part j) ∧
          δ ≤ (G.edgeDensity (part i) (part j) : ℝ) ∧
          (G.edgeDensity (part i) (part j) : ℝ) ≤ 1 - δ) →
        ∃ a b : ℕ, a + b = r ∧
          ∀ {U : Type v} [Fintype U] (H : SimpleGraph U),
            Fintype.card U ≤ m → InHereditaryClass H a b → Nonempty (H ↪g G) := by
  classical
  let δ₁ : ℝ := min δ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
  have hδ₁_half : δ₁ ≤ 1 / 2 := min_le_right _ _
  let m₁ : ℕ := max 1 m
  let R : ℕ := erdosSzekeresBound m₁ m₁
  have hR_pos : 1 ≤ R := erdosSzekeresBound_pos m₁ m₁
  let γ : ℝ := δ₁ / 2
  have hγ_pos : 0 < γ := by positivity
  have hγ_half : γ ≤ 1 / 2 := by dsimp only [γ]; linarith
  let K_max : ℕ := r * m₁
  let ε_in : ℝ := min (1 / (2 * (R : ℝ) ^ 2 + 1)) ((γ / 2) ^ K_max / ((K_max : ℝ) + 1))
  have hε_in_pos : 0 < ε_in := lt_min (by positivity) (by positivity)
  have hε_in_half : ε_in ≤ 1 / 2 := by
    have h1 : 1 / (2 * (R : ℝ) ^ 2 + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.one_le_cast (α := ℝ).2 hR_pos]
    exact (min_le_left _ _).trans h1
  let m_in : ℕ := 2 * R ^ 2
  obtain ⟨M_in, hM_in⟩ := exists_refined_regular_partition.{u} hε_in_pos m_in 1 le_rfl
  have hM_in_pos : 1 ≤ M_in := by
    by_contra h
    have hM0 : M_in = 0 := by omega
    subst hM0
    obtain ⟨P, hP_ge, hP_le, _⟩ := hM_in (⊥ : SimpleGraph (ULift.{u} Unit)) (by simp)
      (fun _ ↦ Finset.univ) (fun a b hab ↦ False.elim (hab (Subsingleton.elim a b))) (by simp)
    have : 2 * R ^ 2 ≤ 0 := (le_max_left _ _).trans (hP_ge.trans hP_le)
    have : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR_pos; omega
  let c_sub : ℝ := 1 / (2 * (M_in : ℝ))
  have hc_pos : 0 < c_sub := by positivity
  have hc_le1 : c_sub ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ M_in := Nat.one_le_cast.2 hM_in_pos; linarith
  let ε₀ : ℝ := min (c_sub * ε_in / 2) (δ₁ / 4)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  let N_req : ℕ := ⌈1 / (γ / 2) ^ K_max⌉₊ + 1
  let n₀ : ℕ := max M_in (2 * M_in * N_req)
  have hR_eps : 2 * (R : ℝ) ^ 2 * ε_in < 1 := by
    have h1 : ε_in ≤ 1 / (2 * (R : ℝ) ^ 2 + 1) := min_le_left _ _
    have h2 : 2 * (R : ℝ) ^ 2 * (1 / (2 * (R : ℝ) ^ 2 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    nlinarith [sq_nonneg (R : ℝ)]
  refine ⟨ε₀, n₀, hε₀_pos, fun {V} _ _ G _ {ε} hε₀ hε part hpart_disj hpart_card hpart_reg ↦ ?_⟩
  choose Q isClq hQ_sub hQ_disj hQ_reg using fun i : Fin r ↦
    extract_monochromatic_regular_subparts G hM_in_pos hε_in_half hγ_half rfl
      hR_eps hM_in (hpart_card i)
  let ClqIdx : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ isClq i = true
  let IndIdx : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ isClq i = false
  let a : ℕ := #ClqIdx
  let b : ℕ := #IndIdx
  have hab : a + b = r := by
    have heq : IndIdx = Finset.univ.filter fun i : Fin r ↦ ¬ (isClq i = true) :=
      filter_congr fun i _ ↦ by cases isClq i <;> simp
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
      (fun i : Fin r ↦ isClq i = true)
    rw [← heq] at h1
    simpa [a, b, ClqIdx, IndIdx] using h1
  let eClq : Fin a ≃ ClqIdx := (Finset.orderIsoOfFin ClqIdx rfl).toEquiv
  let eInd : Fin b ≃ IndIdx := (Finset.orderIsoOfFin IndIdx rfl).toEquiv
  let eType : Fin (a + b) → Fin r :=
    Fin.addCases (fun j ↦ (eClq j).1) (fun j ↦ (eInd j).1)
  have heType_clq : ∀ j : Fin a, isClq (eType (Fin.castAdd b j)) = true := fun j ↦ by
    simp only [eType, Fin.addCases_left]; exact (mem_filter.1 (eClq j).2).2
  have heType_ind : ∀ j : Fin b, isClq (eType (Fin.natAdd a j)) = false := fun j ↦ by
    simp only [eType, Fin.addCases_right]; exact (mem_filter.1 (eInd j).2).2
  refine ⟨a, b, hab, fun {U} _ H hU_card hH_hered ↦ ?_⟩
  set k := Fintype.card U
  have hk_le_m₁ : k ≤ m₁ := hU_card.trans (le_max_right 1 m)
  have hk_le_K : k ≤ K_max := by
    by_cases hr : r = 0
    · subst hr
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      rw [inHereditaryClass_iff] at hH_hered
      obtain ⟨c, _, _⟩ := hH_hered
      have : IsEmpty U := ⟨fun u ↦ Fin.elim0 (by simpa [ha0, hb0] using c u)⟩
      have hk0 : k = 0 := Fintype.card_eq_zero; omega
    · exact hk_le_m₁.trans (Nat.le_mul_of_pos_left m₁ (Nat.pos_of_ne_zero hr))
  rw [inHereditaryClass_iff] at hH_hered
  obtain ⟨c, hc_clq, hc_ind⟩ := hH_hered
  let eU : Fin k ≃ U := (Fintype.equivFinOfCardEq rfl).symm
  let H' : SimpleGraph (Fin k) := H.comap eU
  let φ : Fin k → Fin r := fun w ↦ eType (c (eU w))
  let ψ : Fin k → Fin m₁ := fun w ↦ ⟨w.1, lt_of_lt_of_le w.2 hk_le_m₁⟩
  let B : Fin k → Finset V := fun w ↦ Q (φ w) (ψ w)
  have hB_disj : Pairwise fun u v : Fin k ↦ Disjoint (B u) (B v) := by
    intro u v huv
    by_cases hφ : φ u = φ v
    · dsimp only [B]; rw [hφ]
      exact hQ_disj (φ v) (fun h ↦ huv (Fin.ext (congrArg (Fin.val : Fin m₁ → ℕ) h)))
    · exact (hpart_disj hφ).mono (hQ_sub (φ u) (ψ u)).1 (hQ_sub (φ v) (ψ v)).1
  have hB_reg : ∀ u v : Fin k, u ≠ v →
      G.IsUniform ε_in (B u) (B v) ∧
      (H'.Adj u v → γ ≤ (G.edgeDensity (B u) (B v) : ℝ)) ∧
      (¬ H'.Adj u v → (G.edgeDensity (B u) (B v) : ℝ) ≤ 1 - γ) := by
    intro u v huv
    by_cases hφ : φ u = φ v
    · obtain ⟨hunif, hclq_dir, hind_dir⟩ :=
        hQ_reg (φ u) (ψ u) (ψ v) (fun h ↦ huv (Fin.ext (congrArg (Fin.val : Fin m₁ → ℕ) h)))
      have hc_eq : c (eU u) = c (eU v) := by
        have heType_inj : Function.Injective eType := by
          intro x y hxy
          refine Fin.addCases (motive := fun z ↦ eType z = eType y → z = y)
            (fun x₁ hx₁ ↦ ?_) (fun x₂ hx₂ ↦ ?_) x hxy
          · refine Fin.addCases (motive := fun z ↦ eType (Fin.castAdd b x₁) = eType z →
                Fin.castAdd b x₁ = z) (fun y₁ hy₁ ↦ ?_) (fun y₂ hy₂ ↦ ?_) y hx₁
            · simp only [eType, Fin.addCases_left] at hy₁
              exact congrArg (Fin.castAdd b) (eClq.injective (Subtype.ext hy₁))
            · simp only [eType, Fin.addCases_left, Fin.addCases_right] at hy₂
              have hx_t := (mem_filter.1 (eClq x₁).2).2; rw [hy₂] at hx_t
              have hy_f := (mem_filter.1 (eInd y₂).2).2; simp [hx_t] at hy_f
          · refine Fin.addCases (motive := fun z ↦ eType (Fin.natAdd a x₂) = eType z →
                Fin.natAdd a x₂ = z) (fun y₁ hy₁ ↦ ?_) (fun y₂ hy₂ ↦ ?_) y hx₂
            · simp only [eType, Fin.addCases_left, Fin.addCases_right] at hy₁
              have hx_f := (mem_filter.1 (eInd x₂).2).2; rw [hy₁] at hx_f
              have hy_t := (mem_filter.1 (eClq y₁).2).2; simp [hx_f] at hy_t
            · simp only [eType, Fin.addCases_right] at hy₂
              exact congrArg (Fin.natAdd a) (eInd.injective (Subtype.ext hy₂))
        exact heType_inj hφ
      refine ⟨by simpa only [B, hφ] using hunif, fun hadj ↦ ?_, fun hnadj ↦ ?_⟩
      · refine Fin.addCases (motive := fun z ↦ c (eU u) = z → γ ≤ (G.edgeDensity (B u) (B v) : ℝ))
          (fun j hj ↦ ?_) (fun j hj ↦ False.elim
            (hc_ind j hj (hc_eq.symm.trans hj) (eU.injective.ne huv) hadj)) (c (eU u)) rfl
        have hclq_true : isClq (φ u) = true := by dsimp only [φ]; rw [hj]; exact heType_clq j
        simpa only [B, hφ] using hclq_dir hclq_true
      · refine Fin.addCases (motive := fun z ↦
            c (eU u) = z → (G.edgeDensity (B u) (B v) : ℝ) ≤ 1 - γ)
          (fun j hj ↦ False.elim
            (hnadj (hc_clq j hj (hc_eq.symm.trans hj) (eU.injective.ne huv))))
          (fun j hj ↦ ?_) (c (eU u)) rfl
        have hind_false : isClq (φ u) = false := by dsimp only [φ]; rw [hj]; exact heType_ind j
        simpa only [B, hφ] using hind_dir hind_false
    · obtain ⟨hunif_part, hdens_lo, hdens_hi⟩ := hpart_reg (φ u) (φ v) hφ
      have h2eps : 2 * ε ≤ c_sub * ε_in := by linarith [hε.trans (min_le_left _ _)]
      obtain ⟨hunif_sub, hdens_close⟩ := isUniform_subset G (hQ_sub (φ u) (ψ u)).1
        (hQ_sub (φ v) (ψ v)).1 hc_pos hc_le1 (hQ_sub (φ u) (ψ u)).2.2
        (hQ_sub (φ v) (ψ v)).2.2 hε_in_pos (hε_in_half.trans (by norm_num)) h2eps hunif_part
      have heps_quarter : ε ≤ δ₁ / 4 := hε.trans (min_le_right _ _)
      rw [abs_lt] at hdens_close
      exact ⟨hunif_sub,
        fun _ ↦ by dsimp only [B, γ]; linarith,
        fun _ ↦ by dsimp only [B, γ]; linarith⟩
  have hpow : (γ / 2) ^ K_max ≤ (γ / 2) ^ k :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hk_le_K
  have hε_in_small : ((k : ℝ) + 1) * ε_in ≤ (γ / 2) ^ k := by
    have hk_cast : (k : ℝ) ≤ (K_max : ℝ) := Nat.cast_le.2 hk_le_K
    have h1 : ((k : ℝ) + 1) * ε_in ≤ ((K_max : ℝ) + 1) * ε_in :=
      mul_le_mul_of_nonneg_right (by linarith) hε_in_pos.le
    have h2 : ((K_max : ℝ) + 1) * ε_in ≤ (γ / 2) ^ K_max :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < (K_max : ℝ) + 1)).1 (min_le_right _ _)
    linarith
  have hN_req_bound : 1 ≤ (γ / 2) ^ k * (N_req : ℝ) := by
    have hpow_pos : 0 < (γ / 2) ^ K_max := pow_pos (by positivity) K_max
    have hceil : 1 / (γ / 2) ^ K_max ≤ ⌈1 / (γ / 2) ^ K_max⌉₊ := Nat.le_ceil _
    have hNcast : (⌈1 / (γ / 2) ^ K_max⌉₊ : ℝ) + 1 = (N_req : ℝ) := by simp [N_req]
    have h1 : 1 ≤ (γ / 2) ^ K_max * (N_req : ℝ) := by
      have : (γ / 2) ^ K_max * (1 / (γ / 2) ^ K_max) = 1 := mul_one_div_cancel hpow_pos.ne'
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) N_req]
  obtain ⟨embH'⟩ := exists_induced_of_parts_regular G H' hγ_pos hγ_half hε_in_pos
    hε_in_small hN_req_bound B hB_disj (fun w ↦ (hQ_sub (φ w) (ψ w)).2.1) hB_reg
  let embU : H ↪g H' := ⟨⟨eU.symm, eU.symm.injective⟩, fun {u v} ↦ by simp [H']⟩
  exact ⟨embU.trans embH'⟩

/-- Alon–Balogh–Bollobás–Morris induced embedding lemma:
given `δ > 0` and `m, r ∈ ℕ`, there exist `ε₀ > 0` and `n₀ ∈ ℕ` such that whenever `G` has `r`
pairwise disjoint vertex classes of equal size `n ≥ n₀` with every distinct pair `ε`-regular
(`0 < ε ≤ ε₀`) and of edge density in `[δ, 1 - δ]`, there exist `a + b = r` such that `G`
contains every graph in $\mathcal{H}(a, b)$ on at most `m` vertices as an induced subgraph. -/
theorem exists_induced_of_hereditary_regular.{u, v} {δ : ℝ} (hδ : 0 < δ) (m r : ℕ) :
    ∃ (ε₀ : ℝ) (n₀ : ℕ), 0 < ε₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {n : ℕ} {ε : ℝ}, n₀ ≤ n → 0 < ε → ε ≤ ε₀ →
        ∀ (part : Fin r → Finset V),
        (Pairwise fun i j ↦ Disjoint (part i) (part j)) →
        (∀ i : Fin r, #(part i) = n) →
        (∀ i j : Fin r, i ≠ j →
          G.IsUniform ε (part i) (part j) ∧
          δ ≤ (G.edgeDensity (part i) (part j) : ℝ) ∧
          (G.edgeDensity (part i) (part j) : ℝ) ≤ 1 - δ) →
        ∃ a b : ℕ, a + b = r ∧
          ∀ {U : Type v} [Fintype U] (H : SimpleGraph U),
            Fintype.card U ≤ m → InHereditaryClass H a b → Nonempty (H ↪g G) := by
  obtain ⟨ε₀, n₀, hε₀_pos, hmain⟩ := exists_induced_of_hereditary_regular_ge.{u, v} hδ m r
  exact ⟨ε₀, n₀, hε₀_pos, fun {V} _ _ G _ {n} {ε} hn hε₀ hε part hdisj hcard hreg ↦
    hmain G (ε := ε) hε₀ hε part hdisj (fun i ↦ (hcard i) ▸ hn) hreg⟩

/-! ### Induced Net Graph $F$ in Regular Triples (Corollary 3.3) -/

/-- The 6-vertex net graph $F$ belongs to $\mathcal{H}(a, b)$ for every decomposition
`a + b = 3`. -/
theorem netGraphF_inHereditaryClass {a b : ℕ} (hab : a + b = 3) :
    InHereditaryClass netGraphF a b := by
  rw [inHereditaryClass_iff]
  have ha : a ≤ 3 := by omega
  interval_cases a
  · have hb : b = 3 := by omega
    subst hb
    refine ⟨![0, 1, 2, 2, 0, 1], ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
      intro x hx y hy hxy <;> fin_cases x <;> fin_cases y <;>
      simp_all [netGraphF, netAdjBool]
  · have hb : b = 2 := by omega
    subst hb
    refine ⟨![0, 1, 2, 0, 2, 1], ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
      intro x hx y hy hxy <;> fin_cases x <;> fin_cases y <;>
      simp_all [netGraphF, netAdjBool]
  · have hb : b = 1 := by omega
    subst hb
    refine ⟨![1, 0, 0, 1, 2, 2], ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
      intro x hx y hy hxy <;> fin_cases x <;> fin_cases y <;>
      simp_all [netGraphF, netAdjBool]
  · have hb : b = 0 := by omega
    subst hb
    refine ⟨![0, 1, 2, 0, 1, 2], ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
      intro x hx y hy hxy <;> fin_cases x <;> fin_cases y <;>
      simp_all [netGraphF, netAdjBool]

/-- Corollary 3.3: for every `δ > 0`, there exist `ε₀ > 0` and
`n₀ ∈ ℕ` such that any triple of pairwise disjoint vertex sets `V₁, V₂, V₃` of size at least `n₀`
whose pairs are `ε`-regular (`0 < ε ≤ ε₀`) with edge density in `[δ, 1 - δ]` contains an induced
copy of the 6-vertex net graph $F$. -/
theorem exists_induced_netGraphF_of_regular.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε₀ : ℝ) (n₀ : ℕ), 0 < ε₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        ∀ (part : Fin 3 → Finset V),
        (Pairwise fun i j ↦ Disjoint (part i) (part j)) →
        (∀ i : Fin 3, n₀ ≤ #(part i)) →
        (∀ i j : Fin 3, i ≠ j →
          G.IsUniform ε (part i) (part j) ∧
          δ ≤ (G.edgeDensity (part i) (part j) : ℝ) ∧
          (G.edgeDensity (part i) (part j) : ℝ) ≤ 1 - δ) →
        Nonempty (netGraphF ↪g G) := by
  obtain ⟨ε₀, n₀, hε₀_pos, hmain⟩ := exists_induced_of_hereditary_regular_ge.{u, 0} hδ 6 3
  refine ⟨ε₀, n₀, hε₀_pos, fun {V} _ _ G _ {ε} hε₀ hε part hdisj hcard hreg ↦ ?_⟩
  obtain ⟨a, b, hab, hemb⟩ := hmain G (ε := ε) hε₀ hε part hdisj hcard hreg
  exact hemb netGraphF (by simp) (netGraphF_inHereditaryClass hab)

end Papers.arxiv_2607_12980
