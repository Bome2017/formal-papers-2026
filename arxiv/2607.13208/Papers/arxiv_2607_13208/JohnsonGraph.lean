module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "The Action of the Lie
   Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs",
   arXiv:2607.13208, https://arxiv.org/abs/2607.13208. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.RepresentationTheory.Induction.GelfandPair
public import Papers.arxiv_2607_13208.TensorAction
public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup

import PaperLib.Algebra.MonoidAlgebra.ClassTrace
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# The Multicolored Johnson Graph, Group-Theoretic Model, and Gelfand Pairs

Formalizes Section 4 of Leonid Bedratyuk, *"The Action of the Lie
Algebra $\mathfrak{sl}_n$ on Colored Graphs and Multicolored Johnson Graphs"*, `arXiv:2607.13208`:

1. **Multicolored Johnson graph (`§4.1`)**: `J(m; α)` on words of length `m` over `Fin n` with
   profile `α`, Hamming-distance characterization, bijection with fixed-profile colored graphs,
   and two-state reduction `J(m; (m - k, k)) ≃g J(m, k)`.
2. **Group-theoretic model (`§4.2`)**: `S_m`-invariance of `\mathcal{C}_\alpha`, basis
   `weightSubspaceBasis`, stabilizer `Y_\alpha ≅ S_{\alpha_0} × ⋯ × S_{\alpha_{n-1}}`,
   isomorphism `\mathcal{C}_\alpha ≅ \mathbb{C}[S_m/Y_\alpha]` (`\eqref{permutation_module}`),
   Schreier graph correspondence, orbital decomposition by color pairs `{a, b}`, and the
   transposition class sum identity `\pi_\alpha(T_m) = A_\alpha + (\sum_a \binom{\alpha_a}{2}) I`
   (`\eqref{class_sum_adjacency}`).
3. **Gelfand pairs and multiplicities (`§4.3`)**: multiplicity-free Specht decomposition for
   `n = 2`, proof that `(S_m, Y_{(m-k,k)})` is a Gelfand pair, and the `m = 3`, `α = (1, 1, 1)`
   counterexample (`Y_\alpha = ⊥`, `(S_3, ⊥)` not Gelfand, `S^{(2,1)}` multiplicity `2`, and
   noncommutative commutant `\mathrm{End}_{S_3}(\mathcal{C}_{(1,1,1)})`).

## Source correspondence

- `stattya_sl_n_colored_graphs_eng.tex`: Section 4 (`\label{multislice_graph}`, lines 607–816).

## Formalization Notes

None.
-/

public section

open scoped Finset TensorProduct DirectSum
open CategoryTheory

namespace Papers.arxiv_2607_13208

private lemma comp_swap_eq_self {m n : ℕ} {w : Fin m → Fin n} {s t : Fin m}
    (h : w s = w t) : w ∘ ⇑(Equiv.swap s t) = w := by
  ext i
  rcases eq_or_ne i s with rfl | his
  · simp [h]
  · rcases eq_or_ne i t with rfl | hit
    · simp [h]
    · simp [Equiv.swap_apply_of_ne_of_ne his hit]

private lemma mem_pair_iff_of_pair_eq {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b} : Finset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ a = b := by
  have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto

/-! ### 1. Definition of the Multicolored Johnson Graph (`§4.1`) -/

section MultisliceGraph

/-- Words of length `m` over `Fin n` with fixed color profile `α`, forming the vertices of the
multicolored Johnson graph `J(m; α)`. -/
abbrev MultisliceVertex (m n : ℕ) (α : Fin n → ℕ) : Type :=
  {w : Fin m → Fin n // wordProfile w = α}

/-- The multicolored Johnson graph `J(m; α)`: two words of profile `α` are adjacent iff one is
obtained from the other by exchanging two positions carrying different symbols. -/
def multicoloredJohnsonGraph {m n : ℕ} (α : Fin n → ℕ) :
    SimpleGraph (MultisliceVertex m n α) where
  Adj u v := ∃ s t : Fin m, s ≠ t ∧ u.1 s ≠ u.1 t ∧ v.1 = u.1 ∘ ⇑(Equiv.swap s t)
  symm.symm u v := by
    rintro ⟨s, t, hst, hne, hv⟩
    refine ⟨s, t, hst, ?_, ?_⟩
    · rw [hv, Function.comp_apply, Equiv.swap_apply_left, Function.comp_apply,
        Equiv.swap_apply_right]
      exact hne.symm
    · ext i
      rw [hv, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
  loopless := ⟨fun u h => by
    obtain ⟨s, _, _, hne, hu⟩ := h
    have hs := congrFun hu s
    simp only [Function.comp_apply, Equiv.swap_apply_left] at hs
    exact hne hs⟩

theorem multicoloredJohnsonGraph_def {m n : ℕ} (α : Fin n → ℕ) :
    (multicoloredJohnsonGraph (m := m) α).Adj =
      fun u v => ∃ s t : Fin m, s ≠ t ∧ u.1 s ≠ u.1 t ∧ v.1 = u.1 ∘ ⇑(Equiv.swap s t) :=
  (rfl)

@[simp]
theorem multicoloredJohnsonGraph_adj {m n : ℕ} (α : Fin n → ℕ)
    (u v : MultisliceVertex m n α) :
    (multicoloredJohnsonGraph α).Adj u v ↔
      ∃ s t : Fin m, s ≠ t ∧ u.1 s ≠ u.1 t ∧ v.1 = u.1 ∘ ⇑(Equiv.swap s t) :=
  Iff.rfl

instance instDecidableRelMulticoloredJohnsonGraphAdj {m n : ℕ} (α : Fin n → ℕ) :
    DecidableRel (multicoloredJohnsonGraph (m := m) α).Adj :=
  fun u v => decidable_of_iff
    (∃ s t : Fin m, s ≠ t ∧ u.1 s ≠ u.1 t ∧ v.1 = u.1 ∘ ⇑(Equiv.swap s t))
    (multicoloredJohnsonGraph_adj α u v).symm

/-- Adjacency in `J(m; α)` is equivalent to `u ≠ v` and `v` arising from `u` by a transposition
`τ` of positions. -/
theorem multicoloredJohnsonGraph_adj_iff_exists_swap {m n : ℕ} (α : Fin n → ℕ)
    (u v : MultisliceVertex m n α) :
    (multicoloredJohnsonGraph α).Adj u v ↔
      u ≠ v ∧ ∃ τ : Equiv.Perm (Fin m), τ.IsSwap ∧ v.1 = u.1 ∘ ⇑τ := by
  constructor
  · rintro ⟨s, t, hst, hne, hv⟩
    refine ⟨fun huv => ?_, Equiv.swap s t, Equiv.Perm.swap_isSwap_iff.mpr hst, hv⟩
    have h0 := congrFun (congrArg Subtype.val huv) s
    have h1 := congrFun hv s
    simp only [Function.comp_apply, Equiv.swap_apply_left] at h1
    exact hne (h0.trans h1)
  · rintro ⟨huv, τ, hτ, hv⟩
    obtain ⟨s, t, hst, rfl⟩ := hτ
    exact ⟨s, t, hst, fun hst_eq =>
      huv (Subtype.ext (hv.trans (comp_swap_eq_self hst_eq)).symm), hv⟩

private lemma filter_ne_eq_pair_of_swap {m n : ℕ} {u v : Fin m → Fin n} {s t : Fin m}
    (hne : u s ≠ u t) (hv : v = u ∘ ⇑(Equiv.swap s t)) :
    Finset.univ.filter (fun i : Fin m => u i ≠ v i) = {s, t} := by
  ext i
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hv, Function.comp_apply]
  refine ⟨fun ⟨_, hi⟩ => ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2] at hi
    exact hi rfl
  · rintro (rfl | rfl)
    · simpa [Equiv.swap_apply_left] using hne
    · simpa [Equiv.swap_apply_right] using hne.symm

/-- Each adjacent pair `(u, v)` in `J(m; α)` is connected by a unique transposition. -/
theorem existsUnique_isSwap_of_multicoloredJohnsonGraph_adj {m n : ℕ} {α : Fin n → ℕ}
    {u v : MultisliceVertex m n α} (hadj : (multicoloredJohnsonGraph α).Adj u v) :
    ∃! τ : Equiv.Perm (Fin m), τ.IsSwap ∧ v.1 = u.1 ∘ ⇑τ := by
  obtain ⟨s, t, hst, hne, hv⟩ := hadj
  refine ⟨Equiv.swap s t, ⟨Equiv.Perm.swap_isSwap_iff.mpr hst, hv⟩, ?_⟩
  rintro τ ⟨hτ, hvτ⟩
  obtain ⟨a, b, _, rfl⟩ := hτ
  have hne_ab : u.1 a ≠ u.1 b := fun hEq => by
    have hvs : v.1 s = u.1 s := by rw [hvτ, comp_swap_eq_self hEq]
    have hvs' := congrFun hv s
    simp only [Function.comp_apply, Equiv.swap_apply_left] at hvs'
    exact hne (hvs.symm.trans hvs')
  have hpair : ({s, t} : Finset (Fin m)) = {a, b} :=
    (filter_ne_eq_pair_of_swap hne hv).symm.trans (filter_ne_eq_pair_of_swap hne_ab hvτ)
  rcases mem_pair_iff_of_pair_eq hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
  · rfl
  · exact Equiv.swap_comm _ _
  · exact False.elim (hst h')

/-- Hamming-distance characterization of adjacency in `J(m; α)`: two words of the same profile
are adjacent iff they differ at exactly two positions. -/
theorem multicoloredJohnsonGraph_adj_iff_hamming {m n : ℕ} (α : Fin n → ℕ)
    (u v : MultisliceVertex m n α) :
    (multicoloredJohnsonGraph α).Adj u v ↔
      #(Finset.univ.filter fun s : Fin m => u.1 s ≠ v.1 s) = 2 := by
  constructor
  · rintro ⟨s, t, hst, hne, hv⟩
    rw [filter_ne_eq_pair_of_swap hne hv, Finset.card_pair hst]
  · intro hcard
    rw [Finset.card_eq_two] at hcard
    obtain ⟨s, t, hst, hfilt⟩ := hcard
    have hs_mem : s ∈ Finset.univ.filter (fun i : Fin m => u.1 i ≠ v.1 i) := by
      rw [hfilt]; exact Finset.mem_insert_self s {t}
    have hsu : u.1 s ≠ v.1 s := (Finset.mem_filter.mp hs_mem).2
    have hout : ∀ i : Fin m, i ∉ ({s, t} : Finset (Fin m)) → u.1 i = v.1 i := by
      intro i hi
      by_contra hne
      exact hi (hfilt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hpair_card : ∀ a : Fin n,
        (({s, t} : Finset (Fin m)).filter fun i => u.1 i = a).card =
          (({s, t} : Finset (Fin m)).filter fun i => v.1 i = a).card := by
      intro a
      have htot : (Finset.univ.filter fun i : Fin m => u.1 i = a).card =
          (Finset.univ.filter fun i : Fin m => v.1 i = a).card := by
        rw [← wordProfile_def, ← wordProfile_def, u.2, v.2]
      have hsp := fun (f : Fin m → Fin n) =>
        Finset.card_filter_add_card_filter_not (p := fun i : Fin m => i ∈ ({s, t} : Finset _))
          (s := Finset.univ.filter fun i => f i = a)
      have hu_eq : ((Finset.univ.filter fun i : Fin m => u.1 i = a).filter
          fun i => i ∉ ({s, t} : Finset (Fin m))).card =
          ((Finset.univ.filter fun i : Fin m => v.1 i = a).filter
          fun i => i ∉ ({s, t} : Finset (Fin m))).card := by
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(hout i h2).symm.trans h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨(hout i h2).trans h1, h2⟩⟩
      have hf_in : ∀ (f : Fin m → Fin n),
          ((Finset.univ.filter fun i : Fin m => f i = a).filter
            fun i => i ∈ ({s, t} : Finset (Fin m))) =
            ({s, t} : Finset (Fin m)).filter fun i => f i = a := by
        intro f; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      have h1 := hsp u.1
      have h2 := hsp v.1
      rw [hf_in u.1] at h1
      rw [hf_in v.1] at h2
      omega
    have hvs : v.1 s = u.1 t := by
      have hc := hpair_card (v.1 s)
      have hpos : 0 < (({s, t} : Finset (Fin m)).filter fun i => u.1 i = v.1 s).card := by
        rw [hc]
        exact Finset.card_pos.mpr
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_insert_self s {t}, rfl⟩⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi.1 with rfl | rfl
      · exact False.elim (hsu hi.2)
      · exact hi.2.symm
    have hvt : v.1 t = u.1 s := by
      have hc := hpair_card (u.1 s)
      have hpos : 0 < (({s, t} : Finset (Fin m)).filter fun i => v.1 i = u.1 s).card := by
        rw [← hc]
        exact Finset.card_pos.mpr
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_insert_self s {t}, rfl⟩⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi.1 with rfl | rfl
      · exact False.elim (hsu hi.2.symm)
      · exact hi.2
    refine ⟨s, t, hst, fun h => hsu (h.trans hvs.symm), funext fun i => ?_⟩
    by_cases his : i = s
    · subst his; simp [Equiv.swap_apply_left, hvs]
    · by_cases hit : i = t
      · subst hit; simp [Equiv.swap_apply_right, hvt]
      · simp [Equiv.swap_apply_of_ne_of_ne his hit,
          (hout i (by simp [his, hit])).symm]

/-- Bijection between fixed-profile colored graphs on `K_N` and multislice vertices of length
`N.choose 2` induced by an edge enumeration `enum : E(K_N) ≃ Fin (N.choose 2)`. -/
def coloredGraphMultisliceEquiv {N n : ℕ} (enum : CompleteEdgePos N ≃ Fin (N.choose 2))
    (α : Fin n → ℕ) :
    {c : ColoredGraph N n // ∀ a, (colorClass c a).card = α a} ≃
      MultisliceVertex (N.choose 2) n α where
  toFun c := ⟨c.1 ∘ enum.symm, funext fun a => by
    rw [wordProfile_def, ← c.2 a]
    refine Finset.card_bij (fun s _ => enum.symm s) ?_ ?_ ?_
    · intro s hs; exact (mem_colorClass c.1 a (enum.symm s)).mpr (Finset.mem_filter.mp hs).2
    · intro _ _ _ _ h; exact enum.symm.injective h
    · intro e he
      refine ⟨enum e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, enum.symm_apply_apply e⟩
      simpa using (mem_colorClass c.1 a e).mp he⟩
  invFun w := ⟨w.1 ∘ enum, fun a => by
    rw [← congrFun w.2 a, wordProfile_def]
    refine Finset.card_bij (fun e _ => enum e) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_colorClass (w.1 ∘ enum) a e).mp he⟩
    · intro _ _ _ _ h; exact enum.injective h
    · intro s hs
      refine ⟨enum.symm s, ?_, enum.apply_symm_apply s⟩
      simpa [mem_colorClass] using (Finset.mem_filter.mp hs).2⟩
  left_inv _ := Subtype.ext (funext fun _ => by simp)
  right_inv _ := Subtype.ext (funext fun _ => by simp)

@[simp]
theorem coloredGraphMultisliceEquiv_apply_val {N n : ℕ}
    (enum : CompleteEdgePos N ≃ Fin (N.choose 2)) (α : Fin n → ℕ)
    (c : {c : ColoredGraph N n // ∀ a, (colorClass c a).card = α a}) :
    (coloredGraphMultisliceEquiv enum α c).1 = c.1 ∘ ⇑enum.symm :=
  (rfl)

@[simp]
theorem coloredGraphMultisliceEquiv_symm_apply_val {N n : ℕ}
    (enum : CompleteEdgePos N ≃ Fin (N.choose 2)) (α : Fin n → ℕ)
    (w : MultisliceVertex (N.choose 2) n α) :
    ((coloredGraphMultisliceEquiv enum α).symm w).1 = w.1 ∘ ⇑enum :=
  (rfl)

/-- A fixed-profile colored graph basis vector maps into `\mathcal{C}_\alpha` under the tensor
identification `coloredGraphEquivTensorPower`. -/
theorem coloredGraphBasis_mem_weightSubspace_of_profile {N n : ℕ}
    (enum : CompleteEdgePos N ≃ Fin (N.choose 2)) (α : Fin n → ℕ)
    (c : {c : ColoredGraph N n // ∀ a, (colorClass c a).card = α a}) :
    coloredGraphEquivTensorPower N n enum (coloredGraphBasis N n c.1) ∈
      weightSubspace (N.choose 2) α := by
  have hw : wordProfile (c.1 ∘ ⇑enum.symm) = α := (coloredGraphMultisliceEquiv enum α c).2
  rw [coloredGraphEquivTensorPower_basis]
  convert tensorPowerBasis_mem_weightSubspace (n := n) (m := N.choose 2) (c.1 ∘ ⇑enum.symm)
  exact hw.symm

/-- Classical two-state reduction (`n = 2`, `α = ![m - k, k]`): the multicolored Johnson graph
`J(m; (m - k, k))` is isomorphic to the classical Johnson graph `J(Fin m, k)`. -/
def multicoloredJohnsonGraphTwoEquiv (m k : ℕ) (hk : k ≤ m) :
    multicoloredJohnsonGraph (m := m) (![m - k, k] : Fin 2 → ℕ) ≃g
      SimpleGraph.johnsonGraph (Fin m) k where
  toFun w := ⟨Finset.univ.filter fun i : Fin m => w.1 i = 1, by
    simpa [wordProfile_def] using congrFun w.2 1⟩
  invFun s := ⟨fun i => if i ∈ s.1 then 1 else 0, by
    ext a
    fin_cases a
    · dsimp
      have hfilt : (Finset.univ.filter fun i : Fin m =>
          (if i ∈ s.1 then (1 : Fin 2) else 0) = 0) = s.1ᶜ := by
        ext i; simp
      have hsub : s.1ᶜ.card + k = m := by
        rw [Finset.card_compl, Fintype.card_fin, s.2]
        exact Nat.sub_add_cancel hk
      rw [wordProfile_def, hfilt]
      exact Nat.eq_sub_of_add_eq hsub
    · dsimp
      have hfilt : (Finset.univ.filter fun i : Fin m =>
          (if i ∈ s.1 then (1 : Fin 2) else 0) = 1) = s.1 := by
        ext i; simp
      rw [wordProfile_def, hfilt, s.2]⟩
  left_inv w := Subtype.ext (funext fun i => by
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (w.1 i) with h | h <;> simp [h])
  right_inv s := Subtype.ext (by ext i; simp)
  map_rel_iff' {u v} := by
    rw [SimpleGraph.johnsonGraph_adj, multicoloredJohnsonGraph_adj_iff_hamming]
    set A := Finset.univ.filter fun i : Fin m => u.1 i = 1
    set B := Finset.univ.filter fun i : Fin m => v.1 i = 1
    have hA : A.card = k := by simpa [A, wordProfile_def] using congrFun u.2 1
    have hB : B.card = k := by simpa [B, wordProfile_def] using congrFun v.2 1
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hdiff : (Finset.univ.filter fun i : Fin m => u.1 i ≠ v.1 i) = (A \ B) ∪ (B \ A) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff, A, B]
      rcases h01 (u.1 i) with hu | hu <;> rcases h01 (v.1 i) with hv | hv <;> simp [hu, hv]
    have hdisj : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hc1 : (A \ B).card = k - (A ∩ B).card := by
      have := Finset.card_sdiff_add_card_inter A B; omega
    have hc2 : (B \ A).card = k - (A ∩ B).card := by
      have := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm] at this; omega
    have hcard_le : (A ∩ B).card ≤ k := hA ▸ Finset.card_le_card Finset.inter_subset_left
    rw [hdiff, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    change (A ∩ B).card + 1 = k ↔ (k - (A ∩ B).card) + (k - (A ∩ B).card) = 2
    omega

@[simp]
theorem multicoloredJohnsonGraphTwoEquiv_apply_val (m k : ℕ) (hk : k ≤ m)
    (w : MultisliceVertex m 2 ![m - k, k]) :
    (multicoloredJohnsonGraphTwoEquiv m k hk w).1 =
      Finset.univ.filter fun i : Fin m => w.1 i = 1 :=
  (rfl)

end MultisliceGraph

/-! ### 2. Group-Theoretic Model and Young Permutation Module (`§4.2`) -/

section GroupModel

/-- Permuting the positions of a word preserves its color profile. -/
theorem wordProfile_comp_perm {m n : ℕ} (w : Fin m → Fin n) (σ : Equiv.Perm (Fin m)) :
    wordProfile (w ∘ ⇑σ) = wordProfile w := by
  ext a
  simp only [wordProfile_def]
  refine Finset.card_bij (fun s _ => σ s) (fun _ hs => by simpa using hs)
    (fun _ _ _ _ h => σ.injective h) fun t ht => ⟨σ.symm t, by simpa using ht, by simp⟩

/-- Every weight subspace `\mathcal{C}_\alpha` is invariant under `\pi_m`. -/
theorem permRep_mapsTo_weightSubspace {n m : ℕ} (α : Fin n → ℕ) (σ : Equiv.Perm (Fin m))
    {x : ⨂[ℂ]^m (Fin n → ℂ)} (hx : x ∈ weightSubspace m α) :
    permRep n m σ x ∈ weightSubspace m α := by
  rw [weightSubspace_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    rw [TauCeti.permTensorAction_tensorPowerBasis]
    have hw' : wordProfile (fun i => w (σ.symm i)) = α :=
      (wordProfile_comp_perm w σ⁻¹).trans hw
    simpa only [← hw'] using tensorPowerBasis_mem_weightSubspace (fun i => w (σ.symm i))
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- Restriction `\pi_\alpha` of `\pi_m` to the weight space `\mathcal{C}_\alpha`. -/
noncomputable def permAlphaRep {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    Representation ℂ (Equiv.Perm (Fin m)) (weightSubspace m α) :=
  (permRep n m).subrepresentation (weightSubspace m α) fun σ _ hx =>
    permRep_mapsTo_weightSubspace α σ hx

theorem permAlphaRep_def {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    permAlphaRep m α = (permRep n m).subrepresentation (weightSubspace m α)
      fun σ _ hx => permRep_mapsTo_weightSubspace α σ hx :=
  (rfl)

@[simp]
theorem permAlphaRep_apply_coe {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (σ : Equiv.Perm (Fin m)) (x : weightSubspace m α) :
    (permAlphaRep m α σ x : ⨂[ℂ]^m (Fin n → ℂ)) = permRep n m σ (x : ⨂[ℂ]^m (Fin n → ℂ)) :=
  (rfl)

/-- Linear extension `\pi_\alpha : \mathbb{C}[S_m] \to \mathrm{End}(\mathcal{C}_\alpha)`. -/
noncomputable abbrev permAlphaAlgHom {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin m)) →ₐ[ℂ] Module.End ℂ (weightSubspace m α) :=
  (permAlphaRep m α).asAlgebraHom

theorem permAlphaAlgHom_apply_coe {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin m))) (x : weightSubspace m α) :
    (permAlphaAlgHom m α a x : ⨂[ℂ]^m (Fin n → ℂ)) =
      permAlgHom n m a (x : ⨂[ℂ]^m (Fin n → ℂ)) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [TauCeti.permTensorActionAlgHom_of, MonoidAlgebra.of_apply,
      Representation.asAlgebraHom_single_one]
    rfl
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hf, hg]
  | smul r f hf => simp only [map_smul, LinearMap.smul_apply, SetLike.val_smul, hf]

/-- Standard monomial basis of `\mathcal{C}_\alpha`, indexed by `MultisliceVertex m n α`. -/
noncomputable def weightSubspaceBasis {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    Module.Basis (MultisliceVertex m n α) ℂ (weightSubspace m α) :=
  let v : MultisliceVertex m n α → ⨂[ℂ]^m (Fin n → ℂ) :=
    fun u => TauCeti.tensorPowerBasis ℂ n m u.1
  let hli : LinearIndependent ℂ v :=
    (TauCeti.tensorPowerBasis ℂ n m).linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span ℂ (Set.range v) = weightSubspace m α := by
    rw [weightSubspace_def]; congr 1; ext x; simp [v]
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

@[simp]
theorem weightSubspaceBasis_apply_coe {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (u : MultisliceVertex m n α) :
    (weightSubspaceBasis m α u : ⨂[ℂ]^m (Fin n → ℂ)) = TauCeti.tensorPowerBasis ℂ n m u.1 := by
  rw [weightSubspaceBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]

/-- Finite-dimensional `FDRep` bundle for `\pi_\alpha` on `\mathcal{C}_\alpha`. -/
@[expose] noncomputable def permAlphaFDRep {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    FDRep ℂ (Equiv.Perm (Fin m)) :=
  FDRep.of (permAlphaRep m α)

theorem permAlphaFDRep_ρ {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    (permAlphaFDRep m α).ρ = permAlphaRep m α :=
  FDRep.of_ρ' _

/-- Action of `\pi_\alpha(\sigma)` on basis words `weightSubspaceBasis m α u`. -/
theorem permAlphaRep_weightSubspaceBasis {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (σ : Equiv.Perm (Fin m)) (u : MultisliceVertex m n α) :
    permAlphaRep m α σ (weightSubspaceBasis m α u) =
      weightSubspaceBasis m α ⟨u.1 ∘ ⇑σ⁻¹, (wordProfile_comp_perm u.1 σ⁻¹).trans u.2⟩ := by
  apply Subtype.ext
  rw [permAlphaRep_apply_coe, weightSubspaceBasis_apply_coe, weightSubspaceBasis_apply_coe,
    TauCeti.permTensorAction_tensorPowerBasis]
  rfl

/-- `S_m` acts transitively on words of a fixed profile `α`. -/
theorem exists_perm_of_wordProfile_eq {m n : ℕ} {α : Fin n → ℕ}
    (u v : MultisliceVertex m n α) :
    ∃ σ : Equiv.Perm (Fin m), v.1 = u.1 ∘ ⇑σ⁻¹ := by
  have hcard : ∀ a : Fin n,
      Fintype.card {s : Fin m // u.1 s = a} = Fintype.card {s : Fin m // v.1 s = a} := by
    intro a; rw [Fintype.card_subtype, Fintype.card_subtype, ← wordProfile_def,
      ← wordProfile_def, u.2, v.2]
  let fibEquiv : ∀ a : Fin n, {s : Fin m // u.1 s = a} ≃ {s : Fin m // v.1 s = a} :=
    fun a => Fintype.equivOfCardEq (hcard a)
  let eU : Fin m ≃ Σ a : Fin n, {s : Fin m // u.1 s = a} :=
    { toFun := fun s => ⟨u.1 s, ⟨s, rfl⟩⟩, invFun := fun x => x.2.1,
      left_inv := fun _ => rfl, right_inv := fun ⟨_, ⟨_, hs⟩⟩ => by subst hs; rfl }
  let eV : Fin m ≃ Σ a : Fin n, {s : Fin m // v.1 s = a} :=
    { toFun := fun s => ⟨v.1 s, ⟨s, rfl⟩⟩, invFun := fun x => x.2.1,
      left_inv := fun _ => rfl, right_inv := fun ⟨_, ⟨_, hs⟩⟩ => by subst hs; rfl }
  refine ⟨(eU.trans (Equiv.sigmaCongrRight fibEquiv)).trans eV.symm, funext fun s => ?_⟩
  exact ((fibEquiv (v.1 s)).symm ⟨s, rfl⟩).2.symm

/-- Canonical word `w_\alpha` with color profile `α` (guaranteed by `∑ a, α a = m`). -/
noncomputable def canonicalWord {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m) :
    MultisliceVertex m n α :=
  let h : ∑ a : Fin n, α a = Fintype.card (Fin m) := hα.trans (Fintype.card_fin m).symm
  ⟨(TauCeti.exists_forall_card_filter_eq h).choose, funext fun a => by
    simpa [wordProfile_def] using (TauCeti.exists_forall_card_filter_eq h).choose_spec a⟩

/-- Young stabilizer subgroup `Y_\alpha = \mathrm{Stab}_{S_m}(w_\alpha)` fixing the
fibers of `canonicalWord α hα`. -/
noncomputable abbrev youngFiberSubgroup {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m) :
    Subgroup (Equiv.Perm (Fin m)) :=
  TauCeti.fiberSubgroup (canonicalWord α hα).1

theorem youngFiberSubgroup_def {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m) :
    youngFiberSubgroup α hα = TauCeti.fiberSubgroup (canonicalWord α hα).1 :=
  (rfl)

theorem mem_youngFiberSubgroup {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m)
    (σ : Equiv.Perm (Fin m)) :
    σ ∈ youngFiberSubgroup α hα ↔ ∀ i, (canonicalWord α hα).1 (σ i) = (canonicalWord α hα).1 i :=
  TauCeti.mem_fiberSubgroup

/-- Product decomposition `Y_\alpha \simeq* \prod_{a=0}^{n-1} S_{\alpha_a}`. -/
noncomputable def youngFiberSubgroupMulEquiv {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m) :
    youngFiberSubgroup α hα ≃* ∀ a : Fin n, Equiv.Perm {i // (canonicalWord α hα).1 i = a} :=
  TauCeti.fiberSubgroupMulEquivPiPerm (canonicalWord α hα).1

/-- Coset bijection `S_m / Y_\alpha \simeq V(J(m; α))` given by `\sigma Y_\alpha \mapsto w_\alpha
\circ \sigma^{-1}`. -/
noncomputable def quotientYoungFiberSubgroupEquiv {m n : ℕ} (α : Fin n → ℕ)
    (hα : ∑ a, α a = m) :
    Equiv.Perm (Fin m) ⧸ youngFiberSubgroup α hα ≃ MultisliceVertex m n α :=
  (TauCeti.quotientFiberSubgroupEquiv (canonicalWord α hα).1).trans
    (Equiv.subtypeEquivRight fun c => by
      rw [funext_iff]
      refine forall_congr' fun a => ?_
      rw [wordProfile_def, ← congrFun (canonicalWord α hα).2 a, wordProfile_def]
      convert Iff.rfl)

theorem quotientYoungFiberSubgroupEquiv_apply_val {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m)
    (q : Equiv.Perm (Fin m) ⧸ youngFiberSubgroup α hα) :
    (quotientYoungFiberSubgroupEquiv α hα q).1 =
      (TauCeti.quotientFiberSubgroupEquiv (canonicalWord α hα).1 q).1 :=
  (rfl)

theorem quotientYoungFiberSubgroupEquiv_smul {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m)
    (σ : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin m) ⧸ youngFiberSubgroup α hα) :
    (quotientYoungFiberSubgroupEquiv α hα (σ • q)).1 =
      (quotientYoungFiberSubgroupEquiv α hα q).1 ∘ ⇑σ⁻¹ := by
  rw [quotientYoungFiberSubgroupEquiv_apply_val, quotientYoungFiberSubgroupEquiv_apply_val]
  exact TauCeti.quotientFiberSubgroupEquiv_smul (canonicalWord α hα).1 σ q

/-- Schreier graph correspondence: under `quotientYoungFiberSubgroupEquiv`, a transposition
`(s t)` either fixes a coset (loop, when the two positions carry equal symbols) or moves to an
adjacent vertex in `J(m; α)` (when the symbols differ). -/
theorem quotientYoungFiberSubgroupEquiv_swap_smul {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m)
    {s t : Fin m} (hst : s ≠ t) (q : Equiv.Perm (Fin m) ⧸ youngFiberSubgroup α hα) :
    let u := quotientYoungFiberSubgroupEquiv α hα q
    let v := quotientYoungFiberSubgroupEquiv α hα (Equiv.swap s t • q)
    (u.1 s = u.1 t ↔ Equiv.swap s t • q = q) ∧
      (u.1 s ≠ u.1 t ↔ (multicoloredJohnsonGraph α).Adj u v) := by
  intro u v
  have hv : v.1 = u.1 ∘ ⇑(Equiv.swap s t) := by
    simpa [v, u, Equiv.swap_inv] using
      quotientYoungFiberSubgroupEquiv_smul α hα (Equiv.swap s t) q
  constructor
  · have hiff := TauCeti.smul_eq_self_iff_quotientFiberSubgroupEquiv
      (canonicalWord α hα).1 (Equiv.swap s t) q
    rw [← quotientYoungFiberSubgroupEquiv_apply_val α hα q] at hiff
    refine iff_comm.mp (hiff.trans ?_)
    change u.1 ∘ ⇑(Equiv.swap s t) = u.1 ↔ u.1 s = u.1 t
    exact ⟨fun hcomp => by simpa using (congrFun hcomp s).symm, comp_swap_eq_self⟩
  · constructor
    · intro hne; exact (multicoloredJohnsonGraph_adj α u v).mpr ⟨s, t, hst, hne, hv⟩
    · intro hadj hEq
      exact (multicoloredJohnsonGraph α).ne_of_adj hadj
        (Subtype.ext (hv.trans (comp_swap_eq_self hEq)).symm)

/-- `S_m`-module isomorphism `\mathcal{C}_\alpha \cong \mathbb{C}[S_m / Y_\alpha]`
(`\eqref{permutation_module}`). -/
noncomputable def weightSubspaceEquivQuotientAction {m n : ℕ} (α : Fin n → ℕ)
    (hα : ∑ a, α a = m) :
    (permAlphaRep m α).Equiv
      (Representation.ofMulAction ℂ (Equiv.Perm (Fin m))
        (Equiv.Perm (Fin m) ⧸ youngFiberSubgroup α hα)) :=
  Representation.Equiv.mk
    ((weightSubspaceBasis m α).equiv (MonoidAlgebra.basis _ ℂ)
      (quotientYoungFiberSubgroupEquiv α hα).symm)
    fun σ => by
      apply (weightSubspaceBasis m α).ext
      intro u
      simp only [LinearEquiv.coe_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
        Module.Basis.equiv_apply, MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
        permAlphaRep_weightSubspaceBasis]
      congr 1
      apply (quotientYoungFiberSubgroupEquiv α hα).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply, quotientYoungFiberSubgroupEquiv_smul]
      exact congrArg (fun x : MultisliceVertex m n α => x.1 ∘ ⇑σ⁻¹)
        (Equiv.apply_symm_apply (quotientYoungFiberSubgroupEquiv α hα) u).symm

/-- Partition of `m` obtained by sorting the positive parts of the color profile `α`. -/
def partitionOfProfile {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m) : m.Partition :=
  Nat.Partition.ofSums m (Finset.univ.val.map α)
    (show (Finset.univ.val.map α).sum = m from hα)

theorem partitionOfProfile_parts {m n : ℕ} (α : Fin n → ℕ) (hα : ∑ a, α a = m) :
    (partitionOfProfile α hα).parts = (Finset.univ.val.map α).filter (0 < ·) := by
  rw [partitionOfProfile, Nat.Partition.ofSums_parts]
  congr 1
  ext x
  exact Nat.pos_iff_ne_zero.symm

private lemma exists_equiv_of_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂[e i] = l₁[i]
  | [], [], .nil => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | _ :: _, _ :: _, .cons _ h => by
    obtain ⟨e, he⟩ := exists_equiv_of_perm h
    refine ⟨{
      toFun := Fin.cases 0 fun j => (e j).succ
      invFun := Fin.cases 0 fun j => (e.symm j).succ
      left_inv := Fin.cases rfl fun j => by simp
      right_inv := Fin.cases rfl fun j => by simp },
      Fin.cases rfl fun j => by simpa using he j⟩
  | _ :: _ :: _, _ :: _ :: _, .swap _ _ _ => by
    refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, fun i => ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · have h0 : (⟨k + 2, hk⟩ : Fin _) ≠ ⟨0, by simp⟩ := by intro h; cases h
      have h1 : (⟨k + 2, hk⟩ : Fin _) ≠ ⟨1, by simp⟩ := by intro h; cases h
      simp only [Equiv.swap_apply_of_ne_of_ne h0 h1]
      rfl
  | _, _, .trans h₁ h₂ => by
    obtain ⟨e₁, he₁⟩ := exists_equiv_of_perm h₁
    obtain ⟨e₂, he₂⟩ := exists_equiv_of_perm h₂
    exact ⟨e₁.trans e₂, fun i => (he₂ (e₁ i)).trans (he₁ i)⟩

/-- For any word `f` of profile `α`, `TauCeti.fiberSubgroup f` is conjugate in `S_m` to the
canonical Young subgroup `TauCeti.youngSubgroup (partitionOfProfile α hα)`. -/
theorem exists_perm_fiberSubgroup_conj_eq_youngSubgroup {m n : ℕ} (α : Fin n → ℕ)
    (hα : ∑ a, α a = m) {f : Fin m → Fin n} (hf : wordProfile f = α) :
    ∃ e : Equiv.Perm (Fin m),
      (TauCeti.fiberSubgroup f).map (MulAut.conj e).toMonoidHom =
        TauCeti.youngSubgroup (partitionOfProfile α hα) := by
  classical
  let μ := partitionOfProfile α hα
  let S : Finset (Fin n) := Finset.univ.filter fun a => 0 < α a
  let l₁ : List (Fin n) := S.toList
  let l₂ : List ℕ := μ.parts.sort (· ≥ ·)
  have hperm : (l₁.map α).Perm l₂ := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Finset.coe_toList]
    have h2 : (l₂ : Multiset ℕ) = μ.parts := Multiset.sort_eq μ.parts (· ≥ ·)
    rw [h2, partitionOfProfile_parts, Multiset.filter_map]
    rfl
  obtain ⟨ψ₀, hψ₀⟩ := exists_equiv_of_perm hperm
  let ψ : Fin l₁.length ≃ Fin l₂.length := (finCongr (List.length_map α).symm).trans ψ₀
  have hψ : ∀ i : Fin l₁.length, l₂.get (ψ i) = α l₁[i] := fun i => by
    simpa [ψ, List.get_eq_getElem] using hψ₀ (Fin.cast (List.length_map α).symm i)
  have hbij : Function.Bijective fun i : Fin l₁.length =>
      (⟨l₁[i], Finset.mem_toList.mp (List.getElem_mem i.2)⟩ : S) := by
    refine ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList S)).mp
      (congrArg Subtype.val hij)), ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
    exact ⟨⟨i, hi⟩, Subtype.ext hia⟩
  let φ : Fin l₁.length ≃ S := Equiv.ofBijective _ hbij
  have hf_pos : ∀ s : Fin m, f s ∈ S := fun s => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [← congrFun hf (f s), wordProfile_def]
    exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hcard : ∀ i : Fin l₁.length,
      Fintype.card {s : Fin m // f s = (φ i).1} = l₂.get (ψ i) := fun i => by
    rw [Fintype.card_subtype, ← wordProfile_def, congrFun hf (φ i).1, hψ i]; rfl
  let eFib : ∀ i : Fin l₁.length, {s : Fin m // f s = (φ i).1} ≃ Fin (l₂.get (ψ i)) :=
    fun i => Fintype.equivFinOfCardEq (hcard i)
  let eSplit : (Σ i : Fin l₁.length, {s : Fin m // f s = (φ i).1}) ≃ Fin m :=
    { toFun := fun x => x.2.1
      invFun := fun s => ⟨φ.symm ⟨f s, hf_pos s⟩,
        ⟨s, (congrArg Subtype.val (φ.apply_symm_apply ⟨f s, hf_pos s⟩)).symm⟩⟩
      left_inv := fun ⟨i, ⟨s, hs⟩⟩ => by
        have hi : φ.symm ⟨f s, hf_pos s⟩ = i := φ.symm_apply_eq.mpr (Subtype.ext hs)
        exact Sigma.ext hi ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hi])).mpr rfl)
      right_inv := fun _ => rfl }
  let e : Equiv.Perm (Fin m) :=
    ((eSplit.symm.trans (Equiv.sigmaCongrRight eFib)).trans
      (Equiv.sigmaCongrLeft (β := fun j : Fin l₂.length => Fin (l₂.get j)) ψ)).trans
      (TauCeti.youngBlocksEquiv μ)
  refine ⟨e, ?_⟩
  change (TauCeti.fiberSubgroup f).map (MulAut.conj e).toMonoidHom = TauCeti.youngSubgroup μ
  rw [TauCeti.youngSubgroup_eq_fiberSubgroup μ]
  refine TauCeti.fiberSubgroup_map_conj e fun s t => ?_
  have he_block : ∀ x : Fin m,
      TauCeti.youngBlock μ (e x) = ψ (φ.symm ⟨f x, hf_pos x⟩) := fun x => by
    dsimp only [e, Equiv.trans_apply]
    exact TauCeti.youngBlock_youngBlocksEquiv μ _
  rw [he_block s, he_block t]
  exact ⟨fun hst => congrArg (ψ ∘ φ.symm) (Subtype.ext hst),
    fun hst => congrArg Subtype.val (φ.symm.injective (ψ.injective hst))⟩

/-- Group-algebra module isomorphism `\mathcal{C}_\alpha \cong \mathbb{C}[S_m / Y_\alpha]`
identifying `\pi_\alpha` with the complexified Young permutation module
`\mathbb{C} \otimes_{\mathbb{Q}} M^{\lambda(\alpha)}` (`\eqref{permutation_module}`). -/
theorem nonempty_equiv_weightSubspace_permutationModule {m n : ℕ} (α : Fin n → ℕ)
    (hα : ∑ a, α a = m) :
    Nonempty ((permAlphaRep m α).Equiv
      (Representation.baseChange ℂ
        (TauCeti.permutationModule (R := ℚ) (partitionOfProfile α hα)).ρ)) := by
  obtain ⟨e, he⟩ := exists_perm_fiberSubgroup_conj_eq_youngSubgroup α hα (canonicalWord α hα).2
  let G := Equiv.Perm (Fin m)
  let H₁ := youngFiberSubgroup α hα
  let H₂ := TauCeti.youngSubgroup (partitionOfProfile α hα)
  let mk₁ : G → G ⧸ H₁ := QuotientGroup.mk
  let mk₂ : G → G ⧸ H₂ := QuotientGroup.mk
  let hcoset : G ⧸ H₁ ≃ G ⧸ H₂ :=
    { toFun := Quotient.lift (fun g => mk₂ (g * e⁻¹)) fun g₁ g₂ h12 => by
        refine QuotientGroup.eq.mpr ?_
        have hmem : MulAut.conj e (g₁⁻¹ * g₂) ∈ H₂ := by
          dsimp only [H₂]
          rw [← he]
          exact Subgroup.mem_map_of_mem _ (QuotientGroup.leftRel_apply.mp h12)
        simpa [MulAut.conj_apply, mul_assoc] using hmem
      invFun := Quotient.lift (fun g => mk₁ (g * e)) fun g₁ g₂ h12 => by
        refine QuotientGroup.eq.mpr ?_
        have h12' : g₁⁻¹ * g₂ ∈ H₁.map (MulAut.conj e).toMonoidHom := by
          dsimp only [H₁]
          rw [he]
          exact QuotientGroup.leftRel_apply.mp h12
        rcases Subgroup.mem_map.mp h12' with ⟨x, hx, hxe⟩
        have hx' : x = e⁻¹ * (g₁⁻¹ * g₂) * e := by
          rw [← hxe, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
        have hmem : e⁻¹ * (g₁⁻¹ * g₂) * e ∈ H₁ := hx' ▸ hx
        simpa [mul_assoc] using hmem
      left_inv := Quotient.ind' fun g => by simp [mk₁, mk₂]
      right_inv := Quotient.ind' fun g => by simp [mk₁, mk₂] }
  have hcoset_smul : ∀ (σ : G) (q), hcoset (σ • q) = σ • hcoset q :=
    fun σ => Quotient.ind' fun g => by
      change hcoset (σ • mk₁ g) = σ • hcoset (mk₁ g)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul]
      change mk₂ (σ * g * e⁻¹) = σ • mk₂ (g * e⁻¹)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
  exact ⟨((weightSubspaceEquivQuotientAction α hα).trans
    (TauCeti.ofMulActionEquivCongr ℂ hcoset hcoset_smul)).trans
    (TauCeti.baseChangeOfMulActionEquiv ℚ ℂ G (G ⧸ H₂)).symm⟩

end GroupModel

/-! ### 3. Orbital Decomposition and Transposition Class Sum (`§4.2`) -/

section OrbitalAndClassSum

/-- Color-pair orbital graph on `MultisliceVertex m n α` whose edges exchange one position of
color `a` with one position of color `b` (`a ≠ b`). -/
def pairOrbitalGraph {m n : ℕ} (α : Fin n → ℕ) (a b : Fin n) :
    SimpleGraph (MultisliceVertex m n α) where
  Adj u v := a ≠ b ∧ ∃ s t : Fin m,
    u.1 s = a ∧ u.1 t = b ∧ v.1 = u.1 ∘ ⇑(Equiv.swap s t)
  symm.symm u v := by
    rintro ⟨hab, s, t, hus, hut, hv⟩
    refine ⟨hab, t, s, ?_, ?_, ?_⟩
    · rw [hv, Function.comp_apply, Equiv.swap_apply_right]; exact hus
    · rw [hv, Function.comp_apply, Equiv.swap_apply_left]; exact hut
    · ext i; rw [hv, Function.comp_apply, Function.comp_apply, Equiv.swap_comm t s,
        Equiv.swap_apply_self]
  loopless := ⟨fun u h => by
    obtain ⟨hab, s, _, hus, hut, hu⟩ := h
    have hs := congrFun hu s
    simp only [Function.comp_apply, Equiv.swap_apply_left] at hs
    exact hab (hus.symm.trans (hs.trans hut))⟩

theorem pairOrbitalGraph_def {m n : ℕ} (α : Fin n → ℕ) (a b : Fin n) :
    (pairOrbitalGraph (m := m) α a b).Adj =
      fun u v => a ≠ b ∧ ∃ s t : Fin m,
        u.1 s = a ∧ u.1 t = b ∧ v.1 = u.1 ∘ ⇑(Equiv.swap s t) :=
  (rfl)

@[simp]
theorem pairOrbitalGraph_adj {m n : ℕ} (α : Fin n → ℕ) (a b : Fin n)
    (u v : MultisliceVertex m n α) :
    (pairOrbitalGraph α a b).Adj u v ↔
      a ≠ b ∧ ∃ s t : Fin m, u.1 s = a ∧ u.1 t = b ∧ v.1 = u.1 ∘ ⇑(Equiv.swap s t) :=
  Iff.rfl

theorem pairOrbitalGraph_symm {m n : ℕ} (α : Fin n → ℕ) (a b : Fin n) :
    pairOrbitalGraph (m := m) α a b = pairOrbitalGraph (m := m) α b a := by
  ext u v
  simp only [pairOrbitalGraph_adj]
  exact ⟨fun ⟨hab, s, t, hus, hut, hv⟩ => ⟨hab.symm, t, s, hut, hus, by rwa [Equiv.swap_comm]⟩,
    fun ⟨hba, s, t, hus, hut, hv⟩ => ⟨hba.symm, t, s, hut, hus, by rwa [Equiv.swap_comm]⟩⟩

/-- The multicolored Johnson graph `J(m; α)` is the edge union of `pairOrbitalGraph α a b`. -/
theorem multicoloredJohnsonGraph_eq_iSup_pairOrbitalGraph {m n : ℕ} (α : Fin n → ℕ) :
    multicoloredJohnsonGraph (m := m) α =
      ⨆ a : Fin n, ⨆ b : Fin n, pairOrbitalGraph (m := m) α a b := by
  ext u v
  simp only [multicoloredJohnsonGraph_adj, SimpleGraph.iSup_adj, pairOrbitalGraph_adj]
  exact ⟨fun ⟨s, t, _, hne, hv⟩ => ⟨u.1 s, u.1 t, hne, s, t, rfl, rfl, hv⟩,
    fun ⟨_, _, hab, s, t, hus, hut, hv⟩ =>
      ⟨s, t, fun h => hab (hus.symm.trans ((congrArg u.1 h).trans hut)),
        hus.symm ▸ hut.symm ▸ hab, hv⟩⟩

/-- `J(m; α)` is the union of `pairOrbitalGraph α a b` over unordered pairs `a < b` with
`α a * α b > 0`. -/
theorem multicoloredJohnsonGraph_eq_iSup_pos_pairOrbitalGraph {m n : ℕ} (α : Fin n → ℕ) :
    multicoloredJohnsonGraph (m := m) α =
      ⨆ p : {p : Fin n × Fin n // p.1 < p.2 ∧ 0 < α p.1 * α p.2},
        pairOrbitalGraph (m := m) α p.1.1 p.1.2 := by
  ext u v
  simp only [multicoloredJohnsonGraph_adj, SimpleGraph.iSup_adj, pairOrbitalGraph_adj]
  constructor
  · rintro ⟨s, t, _, hne, hv⟩
    have hpos : ∀ x : Fin m, 0 < α (u.1 x) := fun x => by
      rw [← congrFun u.2 (u.1 x), wordProfile_def]
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨⟨(u.1 s, u.1 t), hlt, Nat.mul_pos (hpos s) (hpos t)⟩, hlt.ne, s, t, rfl, rfl, hv⟩
    · exact ⟨⟨(u.1 t, u.1 s), hlt, Nat.mul_pos (hpos t) (hpos s)⟩, hlt.ne, t, s, rfl, rfl,
        by rwa [Equiv.swap_comm]⟩
  · rintro ⟨_, hab, s, t, hus, hut, hv⟩
    exact ⟨s, t, fun h => hab (hus.symm.trans ((congrArg u.1 h).trans hut)),
      hus.symm ▸ hut.symm ▸ hab, hv⟩

/-- Each color-pair graph `pairOrbitalGraph α a b` is a single `S_m`-orbital on directed edges. -/
theorem pairOrbitalGraph_orbital_transitive {m n : ℕ} {α : Fin n → ℕ} {a b : Fin n}
    {u₁ v₁ u₂ v₂ : MultisliceVertex m n α}
    (h₁ : (pairOrbitalGraph α a b).Adj u₁ v₁) (h₂ : (pairOrbitalGraph α a b).Adj u₂ v₂) :
    ∃ σ : Equiv.Perm (Fin m), u₂.1 = u₁.1 ∘ ⇑σ⁻¹ ∧ v₂.1 = v₁.1 ∘ ⇑σ⁻¹ := by
  obtain ⟨hab, s₁, t₁, hus₁, hut₁, hv₁⟩ := h₁
  obtain ⟨_, s₂, t₂, hus₂, hut₂, hv₂⟩ := h₂
  obtain ⟨π, hπ⟩ := exists_perm_of_wordProfile_eq u₁ u₂
  have hπ' : ∀ i, u₂.1 (π i) = u₁.1 i := fun i => by simpa using congrFun hπ (π i)
  let τ₁ : Equiv.Perm (Fin m) := Equiv.swap (π s₁) s₂
  have hτ₁ : u₂.1 ∘ ⇑τ₁ = u₂.1 := comp_swap_eq_self ((hπ' s₁).trans (hus₁.trans hus₂.symm))
  let τ₂ : Equiv.Perm (Fin m) := Equiv.swap (τ₁ (π t₁)) t₂
  have hτ₂ : u₂.1 ∘ ⇑τ₂ = u₂.1 :=
    comp_swap_eq_self ((congrFun hτ₁ (π t₁)).trans ((hπ' t₁).trans (hut₁.trans hut₂.symm)))
  let σ : Equiv.Perm (Fin m) := τ₂ * τ₁ * π
  have hσ_u : u₂.1 = u₁.1 ∘ ⇑σ⁻¹ := by
    have hfwd : u₂.1 ∘ ⇑σ = u₁.1 := by
      calc u₂.1 ∘ ⇑(τ₂ * τ₁ * π)
          = (u₂.1 ∘ ⇑τ₂) ∘ (⇑τ₁ ∘ ⇑π) := rfl
        _ = u₂.1 ∘ (⇑τ₁ ∘ ⇑π) := by rw [hτ₂]
        _ = (u₂.1 ∘ ⇑τ₁) ∘ ⇑π := rfl
        _ = u₂.1 ∘ ⇑π := by rw [hτ₁]
        _ = u₁.1 := funext hπ'
    funext i
    calc u₂.1 i = u₂.1 (σ (σ⁻¹ i)) := by simp
      _ = (u₂.1 ∘ ⇑σ) (σ⁻¹ i) := rfl
      _ = (u₁.1 ∘ ⇑σ⁻¹) i := congrFun hfwd (σ⁻¹ i)
  have hσ_s : σ s₁ = s₂ := by
    have hs1 : (τ₁ * π) s₁ = s₂ := by simp [τ₁]
    have hne1 : s₂ ≠ τ₁ (π t₁) := fun hEq => by
      have hval := congrArg u₂.1 hEq
      have hr : u₂.1 (τ₁ (π t₁)) = b :=
        (congrFun hτ₁ (π t₁)).trans ((hπ' t₁).trans hut₁)
      exact hab (hus₂.symm.trans (hval.trans hr))
    have hne2 : s₂ ≠ t₂ := fun h => hab (hus₂.symm.trans ((congrArg u₂.1 h).trans hut₂))
    change τ₂ ((τ₁ * π) s₁) = s₂
    rw [hs1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hσ_t : σ t₁ = t₂ := by change τ₂ (τ₁ (π t₁)) = t₂; simp [τ₂]
  have hinv_s : σ⁻¹ s₂ = s₁ := by rw [← hσ_s]; simp
  have hinv_t : σ⁻¹ t₂ = t₁ := by rw [← hσ_t]; simp
  refine ⟨σ, hσ_u, funext fun i => ?_⟩
  rw [hv₂, Function.comp_apply, Function.comp_apply, hv₁, Function.comp_apply]
  have hswap : Equiv.swap s₁ t₁ (σ⁻¹ i) = σ⁻¹ (Equiv.swap s₂ t₂ i) := by
    by_cases his : i = s₂
    · subst his; simp [hinv_s, hinv_t]
    · by_cases hit : i = t₂
      · subst hit; simp [hinv_s, hinv_t]
      · have hns : σ⁻¹ i ≠ s₁ := fun h => his (σ⁻¹.injective (h.trans hinv_s.symm))
        have hnt : σ⁻¹ i ≠ t₁ := fun h => hit (σ⁻¹.injective (h.trans hinv_t.symm))
        rw [Equiv.swap_apply_of_ne_of_ne his hit, Equiv.swap_apply_of_ne_of_ne hns hnt]
  rw [hswap]
  exact congrFun hσ_u (Equiv.swap s₂ t₂ i)

/-- Non-transitivity between distinct color pairs: no element of `Y_\alpha` maps an edge of
`pairOrbitalGraph α a b` at `w_\alpha` to an edge of `pairOrbitalGraph α c d` at `w_\alpha` when
`{a, b} ≠ {c, d}`. -/
theorem not_exists_mem_youngFiberSubgroup_map_between_distinct_color_pairs
    {m n : ℕ} {α : Fin n → ℕ} (hα : ∑ i, α i = m) {a b c d : Fin n}
    (hne_pair : ({a, b} : Finset (Fin n)) ≠ {c, d})
    {u v : MultisliceVertex m n α}
    (hu : (pairOrbitalGraph α a b).Adj (canonicalWord α hα) u)
    (hv : (pairOrbitalGraph α c d).Adj (canonicalWord α hα) v) :
    ¬ ∃ τ ∈ youngFiberSubgroup α hα, v.1 = u.1 ∘ ⇑τ⁻¹ := by
  rintro ⟨τ, hτ, hvu⟩
  obtain ⟨hab, s₁, t₁, hs₁, ht₁, hu_eq⟩ := hu
  obtain ⟨hcd, s₂, t₂, hs₂, ht₂, hv_eq⟩ := hv
  set w₀ := canonicalWord α hα
  have hτ_fwd : ∀ i, w₀.1 (τ i) = w₀.1 i := (mem_youngFiberSubgroup α hα τ).mp hτ
  have hτ_inv : ∀ i, w₀.1 (τ⁻¹ i) = w₀.1 i := fun i =>
    (hτ_fwd (τ⁻¹ i)).symm.trans (by simp)
  have hfilt₁ : Finset.univ.filter (fun i : Fin m => w₀.1 i ≠ v.1 i) = {s₂, t₂} :=
    filter_ne_eq_pair_of_swap (hs₂.symm ▸ ht₂.symm ▸ hcd) hv_eq
  have hvu_swap : v.1 = w₀.1 ∘ ⇑(Equiv.swap (τ s₁) (τ t₁)) := by
    funext i
    rw [hvu, Function.comp_apply, hu_eq, Function.comp_apply, Function.comp_apply]
    by_cases hi1 : i = τ s₁
    · subst hi1; simp [Equiv.swap_apply_left, hτ_fwd]
    · by_cases hi2 : i = τ t₁
      · subst hi2; simp [Equiv.swap_apply_right, hτ_fwd]
      · have hne1 : τ⁻¹ i ≠ s₁ := fun h => hi1 (by
          rw [← h, Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
        have hne2 : τ⁻¹ i ≠ t₁ := fun h => hi2 (by
          rw [← h, Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        exact hτ_inv i
  have hne_τ : w₀.1 (τ s₁) ≠ w₀.1 (τ t₁) := by
    rw [hτ_fwd s₁, hτ_fwd t₁]; exact hs₁.symm ▸ ht₁.symm ▸ hab
  have hpos_eq : ({τ s₁, τ t₁} : Finset (Fin m)) = {s₂, t₂} :=
    (filter_ne_eq_pair_of_swap hne_τ hvu_swap).symm.trans hfilt₁
  have himg := congrArg (Finset.image w₀.1) hpos_eq
  simp only [Finset.image_insert, Finset.image_singleton, hτ_fwd s₁, hτ_fwd t₁] at himg
  rw [hs₁, ht₁, hs₂, ht₂] at himg
  exact hne_pair himg

/-- In the two-state case (`n = 2`), `J(m; α)` coincides with `pairOrbitalGraph α 0 1`. -/
theorem multicoloredJohnsonGraph_twoState_eq_pairOrbitalGraph {m : ℕ} (α : Fin 2 → ℕ) :
    multicoloredJohnsonGraph (m := m) α = pairOrbitalGraph (m := m) α 0 1 := by
  rw [multicoloredJohnsonGraph_eq_iSup_pairOrbitalGraph]
  ext u v
  simp only [SimpleGraph.iSup_adj, pairOrbitalGraph_adj]
  constructor
  · rintro ⟨a, b, hab, s, t, hus, hut, hv⟩
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · exact ⟨by decide, s, t, hus, hut, hv⟩
    · exact ⟨by decide, t, s, hut, hus, by rwa [Equiv.swap_comm]⟩
    · exact False.elim (hab rfl)
  · intro h; exact ⟨0, 1, h⟩

/-- The sum `T_m = \sum_{1 \le r < s \le m} (r s) \in \mathbb{C}[S_m]` of all transpositions. -/
noncomputable def transpositionClassSum (m : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin m)) :=
  ∑ τ ∈ @Finset.filter _ Equiv.Perm.IsSwap (Classical.decPred _) Finset.univ,
    MonoidAlgebra.single τ (1 : ℂ)

theorem transpositionClassSum_def (m : ℕ)
    [DecidablePred (Equiv.Perm.IsSwap : Equiv.Perm (Fin m) → Prop)] :
    transpositionClassSum m =
      ∑ τ ∈ Finset.univ.filter Equiv.Perm.IsSwap, MonoidAlgebra.single τ (1 : ℂ) := by
  dsimp only [transpositionClassSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext τ; simp

/-- Unordered-pair formula `T_m = \sum_{r < s} (r s)`. -/
theorem transpositionClassSum_eq_sum_lt (m : ℕ) :
    transpositionClassSum m =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        MonoidAlgebra.single (Equiv.swap p.1 p.2) (1 : ℂ) := by
  classical
  rw [transpositionClassSum_def]
  refine (Finset.sum_bij (fun p _ => Equiv.swap p.1 p.2) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, Equiv.Perm.swap_isSwap_iff.mpr hp.2.ne⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_filter] at hp₁ hp₂
    have hsup := congrArg Equiv.Perm.support heq
    rw [Equiv.Perm.support_swap hp₁.2.ne, Equiv.Perm.support_swap hp₂.2.ne] at hsup
    rcases mem_pair_iff_of_pair_eq hsup with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · exact Prod.ext h1 h2
    · exact False.elim (lt_asymm hp₁.2 (h1 ▸ h2 ▸ hp₂.2))
    · exact False.elim (hp₁.2.ne h1)
  · intro τ hτ
    obtain ⟨r, s, hrs, rfl⟩ := (Finset.mem_filter.mp hτ).2
    rcases lt_or_gt_of_ne hrs with hlt | hlt
    · exact ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(s, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Equiv.swap_comm s r⟩

/-- Since transpositions form a single conjugacy class in `S_m`, `T_m \in Z(\mathbb{C}[S_m])`. -/
theorem transpositionClassSum_mem_center (m : ℕ) :
    transpositionClassSum m ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin m))) := by
  classical
  rw [MonoidAlgebra.mem_center_iff_coeff_eq_of_isConj]
  intro σ τ hconj
  have hcoeff : ∀ π : Equiv.Perm (Fin m),
      (transpositionClassSum m).coeff π = if π.IsSwap then (1 : ℂ) else 0 := fun π => by
    rw [transpositionClassSum_def]
    simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hcoeff σ, hcoeff τ]
  have hswap : σ.IsSwap ↔ τ.IsSwap := by
    rw [Equiv.Perm.isSwap_iff_cycleType, Equiv.Perm.isSwap_iff_cycleType,
      Equiv.Perm.isConj_iff_cycleType_eq.mp hconj]
  simp [hswap]

/-- Adjacency operator `A_\alpha` on `\mathcal{C}_\alpha` associated with `J(m; α)`. -/
noncomputable def adjOp {n : ℕ} (m : ℕ) (α : Fin n → ℕ) : Module.End ℂ (weightSubspace m α) :=
  (weightSubspaceBasis m α).constr ℂ fun u =>
    ∑ v ∈ Finset.univ.filter ((multicoloredJohnsonGraph (m := m) α).Adj u),
      weightSubspaceBasis m α v

theorem adjOp_def {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    adjOp m α = (weightSubspaceBasis m α).constr ℂ fun u =>
      ∑ v ∈ Finset.univ.filter ((multicoloredJohnsonGraph (m := m) α).Adj u),
        weightSubspaceBasis m α v :=
  (rfl)

@[simp]
theorem adjOp_weightSubspaceBasis {n : ℕ} (m : ℕ) (α : Fin n → ℕ)
    (u : MultisliceVertex m n α) :
    adjOp m α (weightSubspaceBasis m α u) =
      ∑ v ∈ Finset.univ.filter ((multicoloredJohnsonGraph (m := m) α).Adj u),
        weightSubspaceBasis m α v := by
  rw [adjOp_def, Module.Basis.constr_basis]

private lemma card_filter_lt_eq_choose_two {m : ℕ} (s : Finset (Fin m)) :
    #((s ×ˢ s).filter fun p : Fin m × Fin m => p.1 < p.2) = s.card.choose 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hsplit :
        ((insert x s ×ˢ insert x s).filter fun p : Fin m × Fin m => p.1 < p.2) =
          ((s ×ˢ s).filter fun p => p.1 < p.2) ∪
            ((s.filter fun y => x < y).image (x, ·) ∪
              (s.filter fun y => y < x).image (·, x)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact False.elim (lt_irrefl _ hab)
        · exact Or.inr (Or.inl ⟨b, ⟨hb, hab⟩, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, ⟨ha, hab⟩, rfl, rfl⟩)
        · exact Or.inl ⟨⟨ha, hb⟩, hab⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨b, ⟨hb, hab⟩, rfl, rfl⟩ | ⟨a, ⟨ha, hab⟩, rfl, rfl⟩)
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩
        · exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hab⟩
        · exact ⟨⟨Or.inr ha, Or.inl rfl⟩, hab⟩
    have hdisj₁ : Disjoint ((s ×ˢ s).filter fun p => p.1 < p.2)
        ((s.filter fun y => x < y).image (x, ·) ∪
          (s.filter fun y => y < x).image (·, x)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [Finset.mem_filter, Finset.mem_product] at h1
      rcases Finset.mem_union.mp h2 with h2 | h2 <;>
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2 <;> obtain ⟨rfl, rfl⟩ := hy
      · exact hx h1.1.1
      · exact hx h1.1.2
    have hdisj₂ : Disjoint ((s.filter fun y => x < y).image (x, ·))
        ((s.filter fun y => y < x).image (·, x)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨y₁, hy₁, hxy₁⟩ := Finset.mem_image.mp h1
      obtain ⟨y₂, hy₂, hxy₂⟩ := Finset.mem_image.mp h2
      obtain ⟨rfl, rfl⟩ := hxy₁
      have h' := Prod.mk.inj hxy₂
      have hy₁' := (Finset.mem_filter.mp hy₁).2
      have hy₂' := (Finset.mem_filter.mp hy₂).2
      omega
    have hpart : (s.filter fun y => x < y).card + (s.filter fun y => y < x).card = s.card := by
      have hnot : (s.filter fun y => ¬ x < y) = s.filter fun y => y < x := by
        ext y; simp only [Finset.mem_filter, not_lt]
        exact ⟨fun ⟨hy, hle⟩ => ⟨hy, lt_of_le_of_ne hle fun h => hx (h ▸ hy)⟩,
          fun ⟨hy, hlt⟩ => ⟨hy, hlt.le⟩⟩
      have hsum := Finset.card_filter_add_card_filter_not (s := s) (fun y => x < y)
      rwa [hnot] at hsum
    rw [hsplit, Finset.card_union_of_disjoint hdisj₁, Finset.card_union_of_disjoint hdisj₂, ih,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_insert_of_notMem hx, Nat.choose_succ_succ s.card 1,
      show Nat.succ 1 = 2 from rfl, Nat.choose_one_right]
    omega

/-- **Equation `\eqref{class_sum_adjacency}`**: on each weight space `\mathcal{C}_\alpha`, the
action of the transposition class sum `T_m` equals the adjacency operator of `J(m; α)` plus
`\sum_{a=0}^{n-1} \binom{\alpha_a}{2}` times the identity. -/
theorem permAlphaAlgHom_transpositionClassSum {n : ℕ} (m : ℕ) (α : Fin n → ℕ) :
    permAlphaAlgHom m α (transpositionClassSum m) =
      adjOp m α + (∑ a : Fin n, ((α a).choose 2 : ℂ)) • LinearMap.id := by
  apply (weightSubspaceBasis m α).ext
  intro u
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, adjOp_weightSubspaceBasis,
    transpositionClassSum_eq_sum_lt, map_sum, LinearMap.sum_apply]
  have hterm : ∀ p : Fin m × Fin m,
      (permAlphaAlgHom m α) (MonoidAlgebra.single (Equiv.swap p.1 p.2) (1 : ℂ))
          (weightSubspaceBasis m α u) =
        weightSubspaceBasis m α ⟨u.1 ∘ ⇑(Equiv.swap p.1 p.2),
          (wordProfile_comp_perm u.1 (Equiv.swap p.1 p.2)).trans u.2⟩ := fun p => by
    rw [Representation.asAlgebraHom_single_one, permAlphaRep_weightSubspaceBasis]
    simp [Equiv.swap_inv]
  simp_rw [Finset.sum_congr rfl fun p _ => hterm p]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2) (fun p => u.1 p.1 = u.1 p.2),
    add_comm]
  congr 1
  · refine Finset.sum_bij (fun p _ => ⟨u.1 ∘ ⇑(Equiv.swap p.1 p.2),
        (wordProfile_comp_perm u.1 (Equiv.swap p.1 p.2)).trans u.2⟩) ?_ ?_ ?_ fun _ _ => rfl
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (multicoloredJohnsonGraph_adj α u _).mpr
        ⟨p.1, p.2, hp.1.2.ne, hp.2, rfl⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      have hpair : ({p₁.1, p₁.2} : Finset (Fin m)) = {p₂.1, p₂.2} :=
        (filter_ne_eq_pair_of_swap hp₁.2 rfl).symm.trans
          (filter_ne_eq_pair_of_swap hp₂.2 (congrArg Subtype.val heq))
      rcases mem_pair_iff_of_pair_eq hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
      · exact Prod.ext h1 h2
      · exact False.elim (lt_asymm hp₁.1.2 (h1 ▸ h2 ▸ hp₂.1.2))
      · exact False.elim (hp₁.1.2.ne h1)
    · intro v hv
      obtain ⟨r, s, hrs, hne, hv_eq⟩ := (multicoloredJohnsonGraph_adj α u v).mp
        (Finset.mem_filter.mp hv).2
      rcases lt_or_gt_of_ne hrs with hlt | hlt
      · exact ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          hne⟩, Subtype.ext hv_eq.symm⟩
      · exact ⟨(s, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          hne.symm⟩, Subtype.ext (by rw [hv_eq, Equiv.swap_comm])⟩
  · have hcongr : ∀ p ∈ (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).filter
        (fun p => u.1 p.1 = u.1 p.2),
        weightSubspaceBasis m α ⟨u.1 ∘ ⇑(Equiv.swap p.1 p.2),
          (wordProfile_comp_perm u.1 (Equiv.swap p.1 p.2)).trans u.2⟩ =
          weightSubspaceBasis m α u := fun p hp => by
      congr 1; exact Subtype.ext (comp_swap_eq_self (Finset.mem_filter.mp hp).2)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    norm_cast
    have hfib : (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).filter
          (fun p => u.1 p.1 = u.1 p.2) =
        Finset.univ.biUnion fun a : Fin n =>
          ((Finset.univ.filter fun s : Fin m => u.1 s = a) ×ˢ
            (Finset.univ.filter fun s : Fin m => u.1 s = a)).filter
            fun p : Fin m × Fin m => p.1 < p.2 := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      exact ⟨fun ⟨hlt, hij⟩ => ⟨u.1 i, ⟨rfl, hij.symm⟩, hlt⟩,
        fun ⟨a, ⟨hi, hj⟩, hlt⟩ => ⟨hlt, hi.trans hj.symm⟩⟩
    rw [hfib, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [card_filter_lt_eq_choose_two, ← wordProfile_def, congrFun u.2 a]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      exact hab (h1.1.1.symm.trans h2.1.1)

end OrbitalAndClassSum

/-! ### 4. Gelfand Pairs and Multiplicities (`§4.3`) -/

section GelfandPairs

/-- In the two-state case `α = ![m - k, k]`, `partitionOfProfile α hα` equals the two-row
partition `Nat.Partition.twoRow m (min k (m - k)) _`. -/
theorem partitionOfProfile_twoState (m k : ℕ) (hk : k ≤ m)
    (hα : ∑ a : Fin 2, (![m - k, k] : Fin 2 → ℕ) a = m := by simp; omega) :
    partitionOfProfile (![m - k, k] : Fin 2 → ℕ) hα =
      Nat.Partition.twoRow m (min k (m - k)) (by omega) := by
  apply Nat.Partition.ext
  rw [partitionOfProfile_parts, Nat.Partition.twoRow_parts]
  have hfin2 : (Finset.univ : Finset (Fin 2)).val = {0, 1} := by decide
  rw [hfin2]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h0 : k = 0
  · subst h0
    by_cases hm : m = 0
    · subst hm; simp
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      simp [hm_pos, Multiset.filter_singleton]
  · by_cases hkm : k = m
    · subst hkm
      have hk_pos : 0 < k := Nat.pos_of_ne_zero h0
      simp [hk_pos, Multiset.filter_singleton]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero h0
      have hmk_pos : 0 < m - k := by omega
      have hmin_pos : 0 < min k (m - k) := lt_min hk_pos hmk_pos
      rw [ite_eq_left_iff.mpr (fun h => absurd hmin_pos h),
        Multiset.filter_cons_of_pos _ hmk_pos, Multiset.filter_singleton,
        ite_eq_left_iff.mpr (fun h => absurd hk_pos h)]
      rcases le_total k (m - k) with hle | hle
      · rw [min_eq_left hle]
      · rw [min_eq_right hle, show m - (m - k) = k by omega]
        exact Multiset.pair_comm (m - k) k

private theorem character_permAlphaFDRep_eq_sum_kostka {m n : ℕ} (α : Fin n → ℕ)
    (hα : ∑ a, α a = m) :
    (permAlphaFDRep m α).character =
      ∑ lam : m.Partition,
        TauCeti.kostkaNumber lam (partitionOfProfile α hα) •
          (TauCeti.spechtModuleℂ lam).character := by
  funext σ
  have h1 : (permAlphaFDRep m α).character σ =
      algebraMap ℚ ℂ ((TauCeti.permutationModule (R := ℚ) (partitionOfProfile α hα)).ρ.character
        σ) := by
    rw [← Representation.character_baseChange]
    rw [FDRep.character, permAlphaFDRep_ρ]
    exact congrFun
      (Representation.char_iso (nonempty_equiv_weightSubspace_permutationModule α hα).some) σ
  rw [h1, TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar, map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [map_mul, Pi.smul_apply, nsmul_eq_mul, TauCeti.character_spechtModuleℂ_intCast,
    map_natCast, map_intCast]

private theorem character_permutationModuleFDRep_eq_sum_kostka {m : ℕ} (μ : m.Partition) :
    (TauCeti.permutationModuleFDRep (R := ℂ) μ).character =
      ∑ lam : m.Partition,
        TauCeti.kostkaNumber lam μ • (TauCeti.spechtModuleℂ lam).character := by
  funext σ
  have h1 : (TauCeti.permutationModuleFDRep (R := ℂ) μ).character σ =
      algebraMap ℚ ℂ ((TauCeti.permutationModule (R := ℚ) μ).ρ.character σ) := by
    rw [← Representation.character_baseChange, FDRep.character]
    exact (congrFun (Representation.char_iso (TauCeti.baseChangeOfMulActionEquiv ℚ ℂ
      (Equiv.Perm (Fin m)) (Equiv.Perm (Fin m) ⧸ TauCeti.youngSubgroup μ))) σ).symm
  rw [h1, TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar, map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [map_mul, Pi.smul_apply, nsmul_eq_mul, TauCeti.character_spechtModuleℂ_intCast,
    map_natCast, map_intCast]

/-- Exact Specht multiplicity formula for the two-state Young permutation module: `S^\lambda`
occurs with multiplicity `1` if `\lambda = (m - j, j)` for `j \le \min(k, m - k)` and `0`
otherwise. -/
theorem twoState_specht_multiplicity (m k : ℕ) (hk : k ≤ m)
    (hα : ∑ a : Fin 2, (![m - k, k] : Fin 2 → ℕ) a = m := by simp; omega)
    (lam : m.Partition) :
    Module.finrank ℂ (TauCeti.spechtModuleℂ lam ⟶ permAlphaFDRep m (![m - k, k] : Fin 2 → ℕ)) =
      if ∃ (j : ℕ) (_ : j ≤ min k (m - k)),
          lam = Nat.Partition.twoRow m j (by omega) then 1 else 0 := by
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (TauCeti.spechtModuleℂ lam)
    (character_permAlphaFDRep_eq_sum_kostka (![m - k, k] : Fin 2 → ℕ) hα)]
  have hsingle : ∀ nu : m.Partition,
      TauCeti.kostkaNumber nu (partitionOfProfile (![m - k, k] : Fin 2 → ℕ) hα) *
          Module.finrank ℂ (TauCeti.spechtModuleℂ lam ⟶ TauCeti.spechtModuleℂ nu) =
        if nu = lam then
          TauCeti.kostkaNumber lam (partitionOfProfile (![m - k, k] : Fin 2 → ℕ) hα)
        else 0 := fun nu => by
    rw [FDRep.finrank_hom_simple_simple, TauCeti.spechtModuleℂ_iso_iff]
    by_cases h : nu = lam
    · subst h; simp
    · simp [Ne.symm h, h]
  rw [Finset.sum_congr rfl fun nu _ => hsingle nu, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ lam))),
    partitionOfProfile_twoState m k hk hα]
  exact TauCeti.kostkaNumber_twoRow (by omega) lam

/-- **Two-state multiplicity-freeness**: for `n = 2` and `α = (m - k, k)`, the permutation
representation `\mathcal{C}_\alpha \cong \mathbb{C}[S_m / (S_{m-k} \times S_k)]` is
multiplicity-free. -/
theorem twoState_permutationModule_multiplicityFree (m k : ℕ) (hk : k ≤ m)
    (hα : ∑ a : Fin 2, (![m - k, k] : Fin 2 → ℕ) a = m := by simp; omega) :
    (TauCeti.permutationModuleFDRep (R := ℂ)
        (partitionOfProfile ![m - k, k] hα)).IsMultiplicityFree ∧
      (permAlphaFDRep m (![m - k, k] : Fin 2 → ℕ)).IsMultiplicityFree := by
  have hiso : Nonempty
      (permAlphaFDRep m (![m - k, k] : Fin 2 → ℕ) ≅
        TauCeti.permutationModuleFDRep (R := ℂ) (partitionOfProfile ![m - k, k] hα)) := by
    refine FDRep.nonempty_iso_of_character_eq _ _ ?_
    rw [character_permAlphaFDRep_eq_sum_kostka _ hα,
      character_permutationModuleFDRep_eq_sum_kostka]
  have hmf : (permAlphaFDRep m (![m - k, k] : Fin 2 → ℕ)).IsMultiplicityFree := by
    rw [FDRep.isMultiplicityFree_iff]
    intro V _
    obtain ⟨lam, ⟨eV⟩, -⟩ := TauCeti.existsUnique_nonempty_iso_spechtModuleℂ V
    rw [(CategoryTheory.Linear.homCongr ℂ eV (Iso.refl _)).finrank_eq,
      twoState_specht_multiplicity m k hk hα lam]
    split_ifs <;> omega
  exact ⟨hmf.of_iso hiso.some, hmf⟩

/-- Direct-sum decomposition `\mathcal{C}_{(m-k,k)} \cong \bigoplus_{j=0}^{\min(k, m-k)}
S^{(m-j, j)}`. -/
theorem twoState_weightSubspace_iso_directSum_spechtModuleℂ (m k : ℕ) (hk : k ≤ m) :
    Nonempty (permAlphaFDRep m (![m - k, k] : Fin 2 → ℕ) ≅
      FDRep.of (Representation.directSum fun j : Fin (min k (m - k) + 1) =>
        (TauCeti.spechtModuleℂ (Nat.Partition.twoRow m j.1 (by omega))).ρ)) := by
  have hα : ∑ a : Fin 2, (![m - k, k] : Fin 2 → ℕ) a = m := by simp; omega
  refine FDRep.nonempty_iso_of_character_eq _ _ ?_
  funext σ
  have hds : (FDRep.of (Representation.directSum fun j : Fin (min k (m - k) + 1) =>
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow m j.1 (by omega))).ρ)).character σ =
      ∑ j : Fin (min k (m - k) + 1),
        (TauCeti.spechtModuleℂ (Nat.Partition.twoRow m j.1 (by omega))).character σ := by
    change (Representation.directSum fun j : Fin (min k (m - k) + 1) =>
      (TauCeti.spechtModuleℂ (Nat.Partition.twoRow m j.1 (by omega))).ρ).character σ = _
    exact Representation.char_directSum _ σ
  rw [character_permAlphaFDRep_eq_sum_kostka _ hα, partitionOfProfile_twoState m k hk hα, hds]
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [TauCeti.kostkaNumber_twoRow, nsmul_eq_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun lam : m.Partition =>
      ∃ (j : ℕ) (_ : j ≤ min k (m - k)), lam = Nat.Partition.twoRow m j (by omega))]
  refine (Finset.sum_bij (fun j _ => Nat.Partition.twoRow m j.1 (by omega))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1, Nat.lt_succ_iff.mp j.2, rfl⟩)
    (fun j₁ _ j₂ _ h => Fin.ext (Nat.Partition.twoRow_inj h))
    (fun lam hlam => by
      obtain ⟨j, hj, rfl⟩ := (Finset.mem_filter.mp hlam).2
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ => rfl).symm

/-- **Gelfand pair theorem (`§4.3`)**: for `k \le m`, `(S_m, Y_{(m-k,k)})` is a Gelfand pair. -/
theorem isGelfandPair_youngFiberSubgroup_twoState (m k : ℕ) (hk : k ≤ m)
    (hα : ∑ a : Fin 2, (![m - k, k] : Fin 2 → ℕ) a = m := by simp; omega) :
    Subgroup.IsGelfandPair (Equiv.Perm (Fin m))
      (youngFiberSubgroup (![m - k, k] : Fin 2 → ℕ) hα) := by
  obtain ⟨e, he⟩ := exists_perm_fiberSubgroup_conj_eq_youngSubgroup (![m - k, k] : Fin 2 → ℕ) hα
    (canonicalWord (![m - k, k] : Fin 2 → ℕ) hα).2
  have he' : (youngFiberSubgroup (![m - k, k] : Fin 2 → ℕ) hα).map (MulAut.conj e).toMonoidHom =
      TauCeti.youngSubgroup (partitionOfProfile ![m - k, k] hα) := he
  rw [← (MulAut.conj e).isGelfandPair_map_iff (youngFiberSubgroup (![m - k, k] : Fin 2 → ℕ) hα),
    he', Subgroup.isGelfandPair_iff]
  refine ⟨inferInstance, ?_⟩
  rw [FDRep.isGelfandSubgroup_iff_of_finiteIndex]
  let μ := partitionOfProfile (![m - k, k] : Fin 2 → ℕ) hα
  have hiso : Nonempty
      (TauCeti.indFDRep (FDRep.of (Representation.trivial ℂ (TauCeti.youngSubgroup μ) ℂ)) ≅
        TauCeti.permutationModuleFDRep (R := ℂ) μ) := by
    refine FDRep.nonempty_iso_of_character_eq _ _ ?_
    funext σ
    have h1 : (TauCeti.indFDRep (FDRep.of (Representation.trivial ℂ
        (TauCeti.youngSubgroup μ) ℂ))).character σ =
        ((Representation.trivial ℂ (TauCeti.youngSubgroup μ) ℂ).ind
          (TauCeti.youngSubgroup μ).subtype).character σ :=
      congrFun (Representation.char_iso (TauCeti.indFDRepForgetEquiv _)) σ
    rw [h1, TauCeti.char_ind_trivial, TauCeti.char_permutationModuleFDRep]
  exact (twoState_permutationModule_multiplicityFree m k hk hα).1.of_iso hiso.some.symm

/-- For `m = 3` and `α = (1, 1, 1)`, the stabilizer `Y_\alpha` is the trivial subgroup `⊥`. -/
theorem youngFiberSubgroup_three_ones_eq_bot
    (hα : ∑ a : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) a = 3 := by decide) :
    youngFiberSubgroup (![1, 1, 1] : Fin 3 → ℕ) hα = ⊥ := by
  rw [youngFiberSubgroup_def, TauCeti.fiberSubgroup_eq_bot_iff]
  intro s t hst
  set c := (canonicalWord (![1, 1, 1] : Fin 3 → ℕ) hα).1 s
  have hones : ∀ x : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) x = 1 := by decide
  have h1 : (Finset.univ.filter fun i : Fin 3 =>
      (canonicalWord (![1, 1, 1] : Fin 3 → ℕ) hα).1 i = c).card = 1 := by
    rw [← wordProfile_def, congrFun (canonicalWord (![1, 1, 1] : Fin 3 → ℕ) hα).2 c, hones c]
  exact Finset.card_le_one.mp h1.le s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst.symm⟩)

/-- For `m = 3` and `α = (1, 1, 1)`, `(S_3, Y_\alpha)` is *not* a Gelfand pair. -/
theorem not_isGelfandPair_three_ones
    (hα : ∑ a : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) a = 3 := by decide) :
    ¬ Subgroup.IsGelfandPair (Equiv.Perm (Fin 3))
      (youngFiberSubgroup (![1, 1, 1] : Fin 3 → ℕ) hα) := by
  rw [youngFiberSubgroup_three_ones_eq_bot hα]
  exact Subgroup.not_isGelfandPair_perm_fin_three_bot

/-- The Specht module `S^{(2,1)}` has dimension `2` and occurs in `\mathcal{C}_{(1,1,1)}` with
multiplicity `2`. -/
theorem specht_two_one_dim_and_multiplicity_three_ones :
    let lam : (3 : ℕ).Partition := Nat.Partition.twoRow 3 1 (by decide)
    Module.finrank ℂ (TauCeti.spechtModuleℂ lam) = 2 ∧
      Module.finrank ℂ
        (TauCeti.spechtModuleℂ lam ⟶ permAlphaFDRep 3 (![1, 1, 1] : Fin 3 → ℕ)) = 2 := by
  intro lam
  have hpart : lam = TauCeti.Nat.Partition.singletonSecondRow 1 := by
    apply Nat.Partition.ext
    rw [Nat.Partition.twoRow_parts, TauCeti.Nat.Partition.singletonSecondRow_parts]
    simp
  have hdim : Module.finrank ℂ (TauCeti.spechtModuleℂ lam) = 2 := by
    rw [TauCeti.finrank_spechtModuleℂ, hpart, TauCeti.finrank_spechtModule_singletonSecondRow]
  refine ⟨hdim, ?_⟩
  have hα : ∑ a : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) a = 3 := by decide
  let X := permAlphaFDRep 3 (![1, 1, 1] : Fin 3 → ℕ)
  let V := TauCeti.spechtModuleℂ lam
  have hcharX : ∀ σ : Equiv.Perm (Fin 3),
      X.character σ = if σ = 1 then (6 : ℂ) else 0 := fun σ => by
    have h1 : X.character σ =
        (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3))
          (Equiv.Perm (Fin 3) ⧸ youngFiberSubgroup (![1, 1, 1] : Fin 3 → ℕ) hα)).character σ := by
      rw [FDRep.character, permAlphaFDRep_ρ]
      exact congrFun
        (Representation.char_iso (weightSubspaceEquivQuotientAction (![1, 1, 1] : Fin 3 → ℕ) hα))
        σ
    rw [h1, TauCeti.char_ofMulAction, youngFiberSubgroup_three_ones_eq_bot hα]
    by_cases hσ : σ = 1
    · subst hσ
      have hcard : Nat.card {q : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))) //
          (1 : Equiv.Perm (Fin 3)) • q = q} = 6 := by
        have hsub : {q : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))) //
            (1 : Equiv.Perm (Fin 3)) • q = q} ≃ Equiv.Perm (Fin 3) :=
          { toFun := fun q => QuotientGroup.quotientBot q.1
            invFun := fun g => ⟨QuotientGroup.mk g, one_smul _ _⟩
            left_inv := fun q => Subtype.ext (QuotientGroup.quotientBot.symm_apply_apply q.1)
            right_inv := fun g => QuotientGroup.quotientBot.apply_symm_apply g }
        rw [Nat.card_congr hsub, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        decide
      rw [hcard]; norm_num
    · have hempty : IsEmpty {q : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))) //
          σ • q = q} := ⟨fun q => by
        rcases QuotientGroup.mk_surjective q.1 with ⟨g, hg⟩
        have hfix : σ • QuotientGroup.mk g = QuotientGroup.mk g := hg ▸ q.2
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
          Subgroup.mem_bot, inv_mul_eq_one] at hfix
        exact hσ (mul_right_cancel (hfix.trans (one_mul g).symm))⟩
      rw [Nat.card_of_isEmpty]; simp [hσ]
  let _ : Invertible (Nat.card (Equiv.Perm (Fin 3)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hfin : (Module.finrank ℂ (V ⟶ X) : ℂ) = 2 := by
    rw [← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank X V,
      TauCeti.ClassFunction.characterPairing_ofFDRep]
    simp_rw [hcharX, ite_mul, zero_mul]
    have hcard3 : (Nat.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
    have hV1 : V.character 1 = 2 :=
      (Representation.char_one V.ρ).trans (by exact_mod_cast hdim)
    rw [hcard3, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _))), inv_one, hV1]
    norm_num
  exact_mod_cast hfin

/-- For `m = 3` and `α = (1, 1, 1)`, the commutant algebra
`\mathrm{End}_{S_3}(\mathcal{C}_{(1,1,1)})` is noncommutative: there exist two
non-commuting `S_3`-equivariant endomorphisms of `weightSubspace (n := 3) 3 ![1, 1, 1]`. -/
theorem noncommutative_commutant_three_ones :
    ∃ f g : Representation.IntertwiningMap
      (permAlphaRep 3 (![1, 1, 1] : Fin 3 → ℕ))
      (permAlphaRep 3 (![1, 1, 1] : Fin 3 → ℕ)),
      f * g ≠ g * f := by
  let α : Fin 3 → ℕ := ![1, 1, 1]
  have hα_const : ∀ x : Fin 3, α x = 1 := fun x => by fin_cases x <;> rfl
  have hprof : ∀ (τ : Equiv.Perm (Fin 3)) (u : MultisliceVertex 3 3 α),
      wordProfile (⇑τ ∘ u.1) = α := fun τ u => by
    ext a
    rw [wordProfile_def, hα_const a, ← hα_const (τ⁻¹ a), ← congrFun u.2 (τ⁻¹ a), wordProfile_def]
    refine Finset.card_bij (fun s _ => s) (fun s hs => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Equiv.eq_symm_apply τ).mpr (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h => h) fun s hs => ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Equiv.eq_symm_apply τ).mp (Finset.mem_filter.mp hs).2⟩, rfl⟩
  let mkInter : Equiv.Perm (Fin 3) →
      Representation.IntertwiningMap (permAlphaRep 3 α) (permAlphaRep 3 α) := fun τ =>
    { toLinearMap := (weightSubspaceBasis 3 α).constr ℂ fun u =>
        weightSubspaceBasis 3 α ⟨⇑τ ∘ u.1, hprof τ u⟩
      isIntertwining' := fun σ => by
        apply (weightSubspaceBasis 3 α).ext; intro u
        simp only [LinearMap.coe_comp, Function.comp_apply, Module.Basis.constr_basis,
          permAlphaRep_weightSubspaceBasis]
        rfl }
  have hmk : ∀ (τ : Equiv.Perm (Fin 3)) (u : MultisliceVertex 3 3 α),
      mkInter τ (weightSubspaceBasis 3 α u) =
        weightSubspaceBasis 3 α ⟨⇑τ ∘ u.1, hprof τ u⟩ := fun τ u =>
    (weightSubspaceBasis 3 α).constr_basis ℂ _ u
  refine ⟨mkInter (Equiv.swap 0 1), mkInter (Equiv.swap 1 2), fun hcomm => ?_⟩
  let idWord : MultisliceVertex 3 3 α :=
    ⟨id, by ext a; rw [wordProfile_def]; fin_cases a <;> decide⟩
  have happ := DFunLike.congr_fun hcomm (weightSubspaceBasis 3 α idWord)
  have h12 : (mkInter (Equiv.swap 0 1) * mkInter (Equiv.swap 1 2))
      (weightSubspaceBasis 3 α idWord) = weightSubspaceBasis 3 α
        ⟨⇑(Equiv.swap (0 : Fin 3) 1) ∘ ⇑(Equiv.swap (1 : Fin 3) 2) ∘ id,
          hprof _ ⟨_, hprof _ idWord⟩⟩ := by
    change mkInter (Equiv.swap 0 1)
      (mkInter (Equiv.swap 1 2) (weightSubspaceBasis 3 α idWord)) = _
    rw [hmk, hmk]
  have h21 : (mkInter (Equiv.swap 1 2) * mkInter (Equiv.swap 0 1))
      (weightSubspaceBasis 3 α idWord) = weightSubspaceBasis 3 α
        ⟨⇑(Equiv.swap (1 : Fin 3) 2) ∘ ⇑(Equiv.swap (0 : Fin 3) 1) ∘ id,
          hprof _ ⟨_, hprof _ idWord⟩⟩ := by
    change mkInter (Equiv.swap 1 2)
      (mkInter (Equiv.swap 0 1) (weightSubspaceBasis 3 α idWord)) = _
    rw [hmk, hmk]
  rw [h12, h21] at happ
  have h0 := congrFun
    (congrArg Subtype.val ((weightSubspaceBasis 3 α).injective happ)) (0 : Fin 3)
  dsimp only [Function.comp_apply, id_eq] at h0
  exact absurd h0 (by decide)

end GelfandPairs

end Papers.arxiv_2607_13208
