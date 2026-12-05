module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11288.Defs

import Papers.arxiv_2605_11288.ImplantedCycles
import Papers.arxiv_2605_11288.SwitchConfigs
import Papers.arxiv_2605_11288.Switches
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Main Theorem: $2$-Factors with Prescribed Cycle Counts

Formalization of Theorem 1 (`thm:main`, `main.tex:404-408`) and Section 5.4 (`sec:main_proof`,
`main.tex:1358-1372`) of Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg,
*"On $2$-factors of Hamiltonian graphs"* (`arXiv:2605.11288`), together with the Hamiltonian-graph
specialization and unconditional joint-hypothesis non-vacuity checks, inside
`namespace Papers.arxiv_2605_11288`:

* `Papers.arxiv_2605_11288.two_factor_exact_cycles`: for every $\delta \in (0, 1]$, there exist
  $\varepsilon > 0$ and $n_0 \in \mathbb{N}$ such that every $n$-vertex graph $G$ ($n \ge n_0$) with
  $\delta(G) \ge n^{1 - \varepsilon}$ containing a $2$-factor with at most $k$ cycles
  ($1 \le k \le \lfloor n^{1 - \delta} \rfloor$) contains a $2$-factor with exactly $k$ cycles.
* `Papers.arxiv_2605_11288.two_factor_exact_cycles_of_isHamiltonian`: specialization to
  Hamiltonian graphs (`G.IsHamiltonian`).
* `Papers.arxiv_2605_11288.two_factor_exact_cycles_nonvacuous`: unconditional (standard Lean
  axioms only) joint-hypothesis non-vacuity witness on `completeGraph (Fin n)`.
* `Papers.arxiv_2605_11288.lm_switch_nonvacuous`: unconditional (standard Lean axioms only)
  joint-hypothesis non-vacuity witness for `lm_switch` on `completeGraph (Fin n)` and
  `cycleGraph n`.

## Main declarations

- `Papers.arxiv_2605_11288.two_factor_exact_cycles`
- `Papers.arxiv_2605_11288.two_factor_exact_cycles_of_isHamiltonian`
- `Papers.arxiv_2605_11288.two_factor_exact_cycles_nonvacuous`
- `Papers.arxiv_2605_11288.lm_switch_nonvacuous`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 1 (`main.tex:404-408`): Theorem 1 (`thm:main`).
  - Section 5.4 (`sec:main_proof`, `main.tex:1358-1372`): deriving Theorem 1 from Lemma 8
    (`cor:stage`) and Lemma 11 (`lm:switch`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_11288

open Set SimpleGraph

/-! ### Section 1: Asymptotic and Switch Component Helpers -/

section Helpers

private lemma exists_nat_rpow_ge {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ (n : ℝ) ^ α := by
  let M : ℝ := max C 1
  have hM0 : 0 ≤ M := by linarith [le_max_right C 1]
  refine ⟨Nat.ceil (M ^ α⁻¹), fun n hn ↦ ?_⟩
  have hle : M ^ α⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM0 α⁻¹) hle hα.le
  rw [← Real.rpow_mul hM0, inv_mul_cancel₀ hα.ne', Real.rpow_one] at hpow
  exact (le_max_left C 1).trans hpow

private lemma cycleCount_switch_le_add_one {V : Type*} [Finite V] (F : SimpleGraph V)
    (z w x y : V) (hzx : F.Adj z x) (hwy : F.Adj w y) (hzw : z ≠ w) (hxy : x ≠ y)
    (hne1 : s(z, w) ≠ s(z, x)) (hne2 : s(z, w) ≠ s(w, y))
    (hne3 : s(x, y) ≠ s(z, x)) (hne4 : s(x, y) ≠ s(w, y)) :
    cycleCount ((F ⊔ fromEdgeSet {s(z, w), s(x, y)}).deleteEdges {s(z, x), s(w, y)}) ≤
      cycleCount F + 1 := by
  classical
  let H : SimpleGraph V := F ⊔ fromEdgeSet {s(z, w), s(x, y)}
  let F' : SimpleGraph V := H.deleteEdges {s(z, x), s(w, y)}
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype F'.ConnectedComponent := Fintype.ofFinite _
  have hFH : F ≤ H := le_sup_left
  have hF'H : F' ≤ H := H.deleteEdges_le _
  have hH_le_F : cycleCount H ≤ cycleCount F := by
    rw [cycleCount_def, cycleCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective (ConnectedComponent.map (Hom.ofLE hFH))
      fun K ↦ let ⟨v, hv⟩ := K.exists_rep; ⟨F.connectedComponentMk v, hv⟩
  have hHzw : H.Adj z w := Or.inr ⟨Or.inl rfl, hzw⟩
  have hHxy : H.Adj x y := Or.inr ⟨Or.inr rfl, hxy⟩
  have hF'zw : F'.Adj z w := SimpleGraph.deleteEdges_adj.mpr ⟨hHzw, by simp [hne1, hne2]⟩
  have hF'xy : F'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hHxy, by simp [hne3, hne4]⟩
  let K₀ : H.ConnectedComponent := H.connectedComponentMk z
  have hxK₀ : H.connectedComponentMk x = K₀ := (ConnectedComponent.sound (hFH hzx).reachable).symm
  have hwK₀ : H.connectedComponentMk w = K₀ := (ConnectedComponent.sound hHzw.reachable).symm
  have hyK₀ : H.connectedComponentMk y = K₀ :=
    (ConnectedComponent.sound (hFH hwy).reachable).symm.trans hwK₀
  have hwalk_aux : ∀ {v c : V} (p : H.Walk v c), c = z →
      F'.Reachable v z ∨ F'.Reachable v x := by
    intro v c p
    induction p with
    | nil => intro hcz; subst hcz; exact .inl (Reachable.refl _)
    | @cons a b c hab _ ih =>
      intro hcz
      by_cases hdel : s(a, b) ∈ ({s(z, x), s(w, y)} : Set (Sym2 V))
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hdel
        rcases hdel with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact .inl (Reachable.refl _)
        · exact .inr (Reachable.refl _)
        · exact .inl hF'zw.reachable.symm
        · exact .inr hF'xy.reachable.symm
      · have hadj : F'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, hdel⟩
        rcases ih hcz with h | h
        · exact .inl (hadj.reachable.trans h)
        · exact .inr (hadj.reachable.trans h)
  have hwalk_notK₀ : ∀ {u v : V}, H.connectedComponentMk u ≠ K₀ → H.Reachable u v →
      F'.Reachable u v := by
    intro u v hu ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      have hb_ne : H.connectedComponentMk b ≠ K₀ := by
        rwa [← ConnectedComponent.sound hab.reachable]
      have hnot : s(a, b) ∉ ({s(z, x), s(w, y)} : Set (Sym2 V)) := by
        intro hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
        apply hu
        rcases hmem with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · rfl
        · exact hxK₀
        · exact hwK₀
        · exact hyK₀
      exact (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hnot⟩).reachable.trans (ih hb_ne)
  let φ : F'.ConnectedComponent → H.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hF'H)
  let g : F'.ConnectedComponent → H.ConnectedComponent ⊕ Unit :=
    fun K ↦ if K = F'.connectedComponentMk x then Sum.inr () else Sum.inl (φ K)
  have hg_inj : Function.Injective g := by
    intro K₁ K₂ heq
    by_cases h1 : K₁ = F'.connectedComponentMk x <;>
      by_cases h2 : K₂ = F'.connectedComponentMk x <;>
      simp only [g, h1, h2, ↓reduceIte] at heq
    · exact h1.trans h2.symm
    · cases heq
    · cases heq
    · have hφ : φ K₁ = φ K₂ := Sum.inl.inj heq
      obtain ⟨v₁, rfl⟩ := K₁.exists_rep; obtain ⟨v₂, rfl⟩ := K₂.exists_rep
      by_cases hK₀ : H.connectedComponentMk v₁ = K₀
      · obtain ⟨p₁⟩ := ConnectedComponent.exact hK₀
        obtain ⟨p₂⟩ := ConnectedComponent.exact (hK₀.symm.trans hφ).symm
        rcases hwalk_aux p₁ rfl with hz₁ | hx₁
        · rcases hwalk_aux p₂ rfl with hz₂ | hx₂
          · exact ConnectedComponent.sound (hz₁.trans hz₂.symm)
          · exact False.elim (h2 (ConnectedComponent.sound hx₂))
        · exact False.elim (h1 (ConnectedComponent.sound hx₁))
      · exact ConnectedComponent.sound (hwalk_notK₀ hK₀ (ConnectedComponent.exact hφ))
  have hF'_le_H : cycleCount F' ≤ cycleCount H + 1 := by
    rw [cycleCount_def, cycleCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc
      Fintype.card F'.ConnectedComponent ≤ Fintype.card (H.ConnectedComponent ⊕ Unit) :=
        Fintype.card_le_of_injective g hg_inj
      _ = Fintype.card H.ConnectedComponent + 1 := by simp
  change cycleCount F' ≤ cycleCount F + 1
  omega

private lemma adj_iff_of_subset_two_regular {V : Type*} {C₁ C₂ : SimpleGraph V}
    [C₁.LocallyFinite] [C₂.LocallyFinite] (h1 : C₁.IsRegularOfDegree 2)
    (h2 : C₂.IsRegularOfDegree 2) {v : V} (hsub : ∀ w, C₁.Adj v w → C₂.Adj v w) (w : V) :
    C₁.Adj v w ↔ C₂.Adj v w := by
  have hfin_sub : C₁.neighborFinset v ⊆ C₂.neighborFinset v := fun u hu ↦ by
    rw [mem_neighborFinset] at hu ⊢; exact hsub u hu
  have hcard : (C₂.neighborFinset v).card ≤ (C₁.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      h1 v, h2 v]
  have hfin_eq : C₁.neighborFinset v = C₂.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hfin_sub hcard
  have := Finset.ext_iff.mp hfin_eq w
  simpa only [mem_neighborFinset] using this

end Helpers

/-! ### Section 2: Splicing Multi-Cycle $2$-Factors into a Hamilton Cycle -/

section SpliceCycles

private lemma cycleGraph_deleteEdge_reachable {L : ℕ} (hL : 3 ≤ L) (i t : Fin L) :
    ((cycleGraph L).deleteEdges {s(i, ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)}).Reachable
      ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ t := by
  have : NeZero L := ⟨by omega⟩
  let j : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hstep : ∀ d : ℕ, d < L →
      ((cycleGraph L).deleteEdges {s(i, j)}).Reachable j
        ⟨(i.1 + 1 + d) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro d
    induction d with
    | zero => intro _; exact Reachable.refl _
    | succ d ih =>
      intro hd
      let u : Fin L := ⟨(i.1 + 1 + d) % L, Nat.mod_lt _ (by omega)⟩
      let v : Fin L := ⟨(i.1 + 1 + (d + 1)) % L, Nat.mod_lt _ (by omega)⟩
      have hu_ne_i : u ≠ i := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only [u] at hv
        rcases Nat.lt_or_ge (i.1 + 1 + d) L with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hnot_rev : ¬ (u = j ∧ v = i) := by
        rintro ⟨huj, hvi⟩
        have h1 := congrArg Fin.val huj; have h2 := congrArg Fin.val hvi
        dsimp only [u, v, j] at h1 h2
        have h1' : ((i.1 + 1) % L + d) % L = (i.1 + 1) % L := by
          have : (i.1 + 1 + d) % L = ((i.1 + 1) % L + d) % L := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show d < L by omega)]
          omega
        have hd0 : d = 0 := by
          have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L)
          rcases Nat.lt_or_ge ((i.1 + 1) % L + d) L with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at h1'; omega
          · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h1'; omega
        rw [hd0] at h2
        rcases Nat.lt_or_ge (i.1 + 2) L with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hne_edge : s(u, v) ∉ ({s(i, j)} : Set (Sym2 (Fin L))) := by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · exact hu_ne_i h1
        · exact hnot_rev ⟨h1, h2⟩
      have hadj_uv : (cycleGraph L).Adj u v := by
        have h1val : (1 : Fin L).val = 1 := by
          rw [Fin.val_one' (n := L), Nat.mod_eq_of_lt (by omega)]
        have hv1 : v = u + 1 := by
          ext; rw [Fin.val_add, h1val]; dsimp only [u, v]
          rw [Nat.mod_add_mod, ← Nat.add_assoc]
        rw [hv1]; exact TauCeti.cycleGraph_adj_add_one hL u
      exact (ih (by omega)).trans
        (Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hadj_uv, hne_edge⟩))
  let d : ℕ := (t.1 + L - (i.1 + 1) % L) % L
  have hd_lt : d < L := Nat.mod_lt _ (by omega)
  have ht_eq : (⟨(i.1 + 1 + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t := by
    ext; dsimp only [d]
    have hlt := Nat.mod_lt (i.1 + 1) (by omega : 0 < L)
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show (i.1 + 1) % L + (t.1 + L - (i.1 + 1) % L) = t.1 + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
  rw [← ht_eq]; exact hstep d hd_lt

private lemma splice_merge_two {V : Type*} [Finite V] (F : SimpleGraph V)
    (hF : ∀ v : V, (F.neighborSet v).ncard = 2) (a b c d : V)
    (hab : F.Adj a b) (hcd : F.Adj c d)
    (hK_ne : F.connectedComponentMk a ≠ F.connectedComponentMk c) :
    let F' := (F.deleteEdges {s(a, b), s(c, d)}) ⊔ fromEdgeSet {s(a, c), s(b, d)}
    (∀ v : V, (F'.neighborSet v).ncard = 2) ∧
      F'.edgeSet = (F.edgeSet \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)} ∧
      Disjoint ({s(a, c), s(b, d)} : Set (Sym2 V)) F.edgeSet ∧
      (∀ u v : V, F.Reachable u v → F'.Reachable u v) ∧
      F'.Reachable a c ∧
      cycleCount F' + 1 = cycleCount F := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let F' : SimpleGraph V := (F.deleteEdges {s(a, b), s(c, d)}) ⊔ fromEdgeSet {s(a, c), s(b, d)}
  have hF_deg : F.IsRegularOfDegree 2 := fun v ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; exact hF v
  have hK_b : F.connectedComponentMk b = F.connectedComponentMk a :=
    (ConnectedComponent.sound hab.reachable).symm
  have hK_d : F.connectedComponentMk d = F.connectedComponentMk c :=
    (ConnectedComponent.sound hcd.reachable).symm
  have hac : a ≠ c := fun h ↦ hK_ne (congrArg F.connectedComponentMk h)
  have had : a ≠ d := fun h ↦ hK_ne (hK_d ▸ congrArg F.connectedComponentMk h)
  have hbc : b ≠ c := fun h ↦ hK_ne (hK_b ▸ congrArg F.connectedComponentMk h)
  have hbd : b ≠ d := fun h ↦ hK_ne (hK_b ▸ hK_d ▸ congrArg F.connectedComponentMk h)
  have hdisj : Disjoint ({s(a, c), s(b, d)} : Set (Sym2 V)) F.edgeSet := by
    rw [Set.disjoint_left]
    rintro e (rfl | rfl) he
    · exact hK_ne (ConnectedComponent.sound (F.mem_edgeSet.mp he).reachable)
    · exact hK_ne (hK_b ▸ hK_d ▸ ConnectedComponent.sound (F.mem_edgeSet.mp he).reachable)
  have hedge : F'.edgeSet = (F.edgeSet \ {s(a, b), s(c, d)}) ∪ {s(a, c), s(b, d)} := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [F', SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
      SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨hxy, hnot⟩ | ⟨h | h, _⟩) <;> [exact .inl ⟨hxy,
      hnot⟩; exact .inr (.inl h); exact .inr (.inr h)]
    · rintro (⟨hxy, hnot⟩ | (h | h))
      · exact .inl ⟨hxy, hnot⟩
      · refine .inr ⟨.inl h, fun hxy ↦ ?_⟩
        rw [hxy, Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hac rfl
      · refine .inr ⟨.inr h, fun hxy ↦ ?_⟩
        rw [hxy, Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hbd rfl
  have hdeg_swap : ∀ p q r : V, F.Adj p q → ¬ F.Adj p r →
      (∀ w, F'.Adj p w ↔ (F.Adj p w ∧ w ≠ q) ∨ w = r) → (F'.neighborSet p).ncard = 2 := by
    intro p q r hpq hnpr hiff
    have hnb : F'.neighborFinset p = insert r ((F.neighborFinset p).erase q) := by
      ext w; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset,
        hiff w]
      tauto
    have hq_mem : q ∈ F.neighborFinset p := (F.mem_neighborFinset p q).mpr hpq
    have hr_not : r ∉ (F.neighborFinset p).erase q := fun h ↦
      hnpr ((F.mem_neighborFinset p r).mp (Finset.mem_of_mem_erase h))
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, hnb,
      Finset.card_insert_of_notMem hr_not, Finset.card_erase_of_mem hq_mem,
      SimpleGraph.card_neighborFinset_eq_degree, hF_deg p]
  have hF'_deg : ∀ v : V, (F'.neighborSet v).ncard = 2 := by
    intro v
    have hadj_iff : ∀ p q r : V,
        (∀ u, s(p, u) ∈ ({s(a, b), s(c, d)} : Set (Sym2 V)) ↔ u = q) →
        (∀ u, s(p, u) ∈ ({s(a, c), s(b, d)} : Set (Sym2 V)) ↔ u = r) → p ≠ r →
        ∀ u, F'.Adj p u ↔ (F.Adj p u ∧ u ≠ q) ∨ u = r := fun p q r hd ha hpr u ↦ by
      simp only [F', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
        SimpleGraph.fromEdgeSet_adj, hd u, ha u]
      constructor <;> [rintro (h | ⟨rfl, _⟩); rintro (h | rfl)] <;> tauto
    by_cases hva : v = a
    · rcases hva with rfl
      exact hdeg_swap v b c hab (fun h ↦ hK_ne (ConnectedComponent.sound h.reachable))
        (hadj_iff v b c (fun u ↦ by simp [hac, had, hab.ne]) (fun u ↦ by simp [hac, hab.ne,
          had]) hac)
    · by_cases hvb : v = b
      · rcases hvb with rfl
        exact hdeg_swap v a d hab.symm
          (fun h ↦ hK_ne (hK_b ▸ hK_d ▸ ConnectedComponent.sound h.reachable))
          (hadj_iff v a d (fun u ↦ by simp [hbc, hbd, hab.ne.symm])
            (fun u ↦ by simp [hbc, hbd, hab.ne.symm]) hbd)
      · by_cases hvc : v = c
        · rcases hvc with rfl
          exact hdeg_swap v d a hcd (fun h ↦ hK_ne (ConnectedComponent.sound h.reachable).symm)
            (hadj_iff v d a (fun u ↦ by simp [hac.symm, hbc.symm, hcd.ne])
              (fun u ↦ by simp [hac.symm, hbc.symm, hcd.ne]) hac.symm)
        · by_cases hvd : v = d
          · rcases hvd with rfl
            exact hdeg_swap v c b hcd.symm
              (fun h ↦ hK_ne (hK_b ▸ hK_d ▸ (ConnectedComponent.sound h.reachable).symm))
              (hadj_iff v c b (fun u ↦ by simp [had.symm, hbd.symm, hcd.ne.symm])
                (fun u ↦ by simp [had.symm, hbd.symm, hcd.ne.symm]) hbd.symm)
          · have hnb : F'.neighborSet v = F.neighborSet v := by
              ext u
              simp only [F', mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
                SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
              constructor
              · rintro (⟨h, _⟩ | ⟨h | h, _⟩) <;>
                  [exact h; exact False.elim (by rcases h with ⟨rfl, _⟩ | ⟨rfl,
                    _⟩ <;> contradiction);
                    exact False.elim (by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction)]
              · exact fun h ↦ .inl ⟨h, fun hm ↦ by
                  rcases hm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction⟩
            rw [hnb, hF v]
  have hcomp_del : ∀ p q : V, F.Adj p q →
      (∀ x y : V, F.connectedComponentMk x = F.connectedComponentMk p →
        F.connectedComponentMk y = F.connectedComponentMk p →
        s(x, y) ∉ ({s(a, b), s(c, d)} : Set _) ∨ s(x, y) = s(p, q)) →
      ∀ u ∈ (F.connectedComponentMk p).supp, F'.Reachable p u := by
    intro p q hpq havoid u hu
    let K : F.ConnectedComponent := F.connectedComponentMk p
    obtain ⟨hL, ⟨e⟩⟩ := exists_cycleGraph_iso_of_isRegularOfDegree_two hF_deg K
    have : NeZero (Nat.card K.supp) := ⟨by omega⟩
    let ip : Fin (Nat.card K.supp) := e.symm ⟨p, rfl⟩
    let iq : Fin (Nat.card K.supp) := e.symm ⟨q, (ConnectedComponent.sound hpq.reachable).symm⟩
    have hadj_ipq : (cycleGraph (Nat.card K.supp)).Adj ip iq := by
      rw [e.symm.map_rel_iff]; exact hpq
    have hdel_reach : ∀ r s : Fin (Nat.card K.supp),
        ((cycleGraph (Nat.card K.supp)).deleteEdges {s(ip, iq)}).Reachable r s := by
      have h1val : (1 : Fin (Nat.card K.supp)).val = 1 := by
        rw [Fin.val_one' (n := Nat.card K.supp), Nat.mod_eq_of_lt (by omega)]
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_ipq with h_eq | h_eq
      · have hip1 : iq = ⟨(ip.1 + 1) % Nat.card K.supp, Nat.mod_lt _ (by omega)⟩ := by
          rw [h_eq]; ext; rw [Fin.val_add, h1val]
        intro r s; rw [hip1]
        exact (cycleGraph_deleteEdge_reachable hL ip r).symm.trans
          (cycleGraph_deleteEdge_reachable hL ip s)
      · have hiq1 : ip = ⟨(iq.1 + 1) % Nat.card K.supp, Nat.mod_lt _ (by omega)⟩ := by
          rw [h_eq]; ext; rw [Fin.val_add, h1val]
        intro r s; rw [Sym2.eq_swap, hiq1]
        exact (cycleGraph_deleteEdge_reachable hL iq r).symm.trans
          (cycleGraph_deleteEdge_reachable hL iq s)
    let f : (cycleGraph (Nat.card K.supp)).deleteEdges {s(ip, iq)} →g F' :=
      { toFun := fun t ↦ (e t).1
        map_rel' := by
          intro r s hrs; rw [SimpleGraph.deleteEdges_adj] at hrs
          refine .inl (SimpleGraph.deleteEdges_adj.mpr ⟨e.map_rel_iff.mpr hrs.1, fun hm ↦ hrs.2 ?_⟩)
          rcases havoid (e r).1 (e s).1 (e r).2 (e s).2 with hnot | heq
          · exact False.elim (hnot hm)
          · rw [Sym2.eq_iff] at heq
            rw [Set.mem_singleton_iff, Sym2.eq_iff]
            have hip : (e ip).1 = p := congrArg Subtype.val (e.apply_symm_apply _)
            have hiq : (e iq).1 = q := congrArg Subtype.val (e.apply_symm_apply _)
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact .inl ⟨e.injective (Subtype.ext (h1.trans hip.symm)),
                e.injective (Subtype.ext (h2.trans hiq.symm))⟩
            · exact .inr ⟨e.injective (Subtype.ext (h1.trans hiq.symm)),
                e.injective (Subtype.ext (h2.trans hip.symm))⟩ }
    simpa [f, ip] using (hdel_reach ip (e.symm ⟨u, hu⟩)).map f
  have hcomp_a : ∀ u ∈ (F.connectedComponentMk a).supp, F'.Reachable a u :=
    hcomp_del a b hab fun x y hx hy ↦ by
      by_cases h1 : s(x, y) = s(c, d)
      · exfalso; rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hK_ne hx.symm; exact hK_ne hy.symm]
      · by_cases h2 : s(x, y) = s(a, b) <;> [exact .inr h2; exact .inl (by simp [h1, h2])]
  have hcomp_c : ∀ u ∈ (F.connectedComponentMk c).supp, F'.Reachable c u :=
    hcomp_del c d hcd fun x y hx hy ↦ by
      by_cases h1 : s(x, y) = s(a, b)
      · exfalso; rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hK_ne hx; exact hK_ne hy]
      · by_cases h2 : s(x, y) = s(c, d) <;> [exact .inr h2; exact .inl (by simp [h1, h2])]
  have hF'_ac : F'.Reachable a c := Adj.reachable (G := F') (Or.inr ⟨.inl rfl, hac⟩)
  have hreach_mono : ∀ u v : V, F.Reachable u v → F'.Reachable u v := by
    intro u v huv
    by_cases hua : F.connectedComponentMk u = F.connectedComponentMk a
    · exact (hcomp_a u hua).symm.trans (hcomp_a v ((ConnectedComponent.sound huv).symm.trans hua))
    · by_cases huc : F.connectedComponentMk u = F.connectedComponentMk c
      · exact (hcomp_c u huc).symm.trans (hcomp_c v ((ConnectedComponent.sound huv).symm.trans huc))
      · obtain ⟨p⟩ := huv
        induction p with
        | nil => exact Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hy_a : F.connectedComponentMk y ≠ F.connectedComponentMk a := by
            rwa [← ConnectedComponent.sound hxy.reachable]
          have hy_c : F.connectedComponentMk y ≠ F.connectedComponentMk c := by
            rwa [← ConnectedComponent.sound hxy.reachable]
          have hnot : s(x, y) ∉ ({s(a, b), s(c, d)} : Set (Sym2 V)) := by
            intro hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
            rcases hm with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩) <;>
              first | exact hua rfl | exact hua hK_b | exact huc rfl | exact huc hK_d
          exact (Adj.reachable (G := F') (.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hnot⟩))).trans
            (ih hy_a hy_c)
  have hreach_iff : ∀ u v : V, F'.Reachable u v ↔ F.Reachable u v ∨
      ((F.connectedComponentMk u = F.connectedComponentMk a ∨
        F.connectedComponentMk u = F.connectedComponentMk c) ∧
       (F.connectedComponentMk v = F.connectedComponentMk a ∨
        F.connectedComponentMk v = F.connectedComponentMk c)) := by
    intro u v; constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact .inl (Reachable.refl _)
      | @cons x y z hxy _ ih =>
        have hstep : F.Reachable x y ∨
            ((F.connectedComponentMk x = F.connectedComponentMk a ∨
              F.connectedComponentMk x = F.connectedComponentMk c) ∧
             (F.connectedComponentMk y = F.connectedComponentMk a ∨
              F.connectedComponentMk y = F.connectedComponentMk c)) := by
          rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at hxy
          rcases hxy with h | ⟨hm, _⟩
          · exact .inl h.1.reachable
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
            rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact .inr ⟨.inl rfl, .inr rfl⟩
            · exact .inr ⟨.inr rfl, .inl rfl⟩
            · exact .inr ⟨.inl hK_b, .inr hK_d⟩
            · exact .inr ⟨.inr hK_d, .inl hK_b⟩
        rcases hstep with hxyF | ⟨hxK, hyK⟩ <;> rcases ih with hyzF | ⟨hyK', hzK⟩
        · exact .inl (hxyF.trans hyzF)
        · exact .inr ⟨by rcases hyK' with h | h <;> [left; right] <;>
            exact (ConnectedComponent.sound hxyF).trans h, hzK⟩
        · exact .inr ⟨hxK, by rcases hyK with h | h <;> [left; right] <;>
            exact (ConnectedComponent.sound hyzF).symm.trans h⟩
        · exact .inr ⟨hxK, hzK⟩
    · rintro (huv | ⟨hu, hv⟩)
      · exact hreach_mono u v huv
      · have h2a : ∀ q, F.connectedComponentMk q = F.connectedComponentMk a ∨
            F.connectedComponentMk q = F.connectedComponentMk c → F'.Reachable a q := by
          rintro q (hq | hq) <;> [exact hcomp_a q hq; exact hF'_ac.trans (hcomp_c q hq)]
        exact (h2a u hu).symm.trans (h2a v hv)
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype F'.ConnectedComponent := Fintype.ofFinite _
  let Ka : F.ConnectedComponent := F.connectedComponentMk a
  let Kc : F.ConnectedComponent := F.connectedComponentMk c
  let rep (K : F.ConnectedComponent) : V := Classical.choose K.exists_rep
  have hrep : ∀ K, F.connectedComponentMk (rep K) = K := fun K ↦ Classical.choose_spec K.exists_rep
  let ψ : {K : F.ConnectedComponent // K ≠ Kc} → F'.ConnectedComponent :=
    fun K ↦ F'.connectedComponentMk (rep K.1)
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · rintro ⟨K₁, h1⟩ ⟨K₂, h2⟩ heq
      have hr := (hreach_iff (rep K₁) (rep K₂)).mp (ConnectedComponent.exact heq)
      rw [hrep K₁, hrep K₂] at hr
      rcases hr with hF12 | ⟨hKa1, hKa2⟩
      · congr 1; exact (hrep K₁).symm.trans ((ConnectedComponent.sound hF12).trans (hrep K₂))
      · rcases hKa1 with hKa1 | hKc1 <;> rcases hKa2 with hKa2 | hKc2
        · congr 1; exact hKa1.trans hKa2.symm
        · exact False.elim (h2 hKc2)
        · exact False.elim (h1 hKc1)
        · exact False.elim (h1 hKc1)
    · intro K'; obtain ⟨v, rfl⟩ := K'.exists_rep
      by_cases hvc : F.connectedComponentMk v = Kc
      · refine ⟨⟨Ka, hK_ne⟩, ConnectedComponent.sound ?_⟩
        rw [hreach_iff]; exact .inr ⟨.inl (hrep Ka), .inr hvc⟩
      · refine ⟨⟨F.connectedComponentMk v, hvc⟩, ConnectedComponent.sound ?_⟩
        rw [hreach_iff]; exact .inl (ConnectedComponent.exact (hrep _))
  have hcnt : cycleCount F' + 1 = cycleCount F := by
    rw [cycleCount_def, cycleCount_def, ← Nat.card_congr (Equiv.ofBijective ψ hψ_bij),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsum : Fintype.card {K : F.ConnectedComponent // K ≠ Kc} =
        Fintype.card F.ConnectedComponent -
          Fintype.card {x // (fun K : F.ConnectedComponent ↦ K = Kc) x} :=
      (Fintype.card_congr (Equiv.refl _)).trans
        (Fintype.card_subtype_compl (fun K : F.ConnectedComponent ↦ K = Kc))
    have huniq : Fintype.card {x // (fun K : F.ConnectedComponent ↦ K = Kc) x} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨Kc, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    have h1 : 1 ≤ Fintype.card F.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨Ka⟩
    rw [huniq] at hsum; omega
  exact ⟨hF'_deg, hedge, hdisj, hreach_mono, hF'_ac, hcnt⟩

private structure SpliceSetup (V : Type*) (G C₀ : SimpleGraph V) (ℓ : ℕ) where
  E_minus : Set (Sym2 V)
  E_plus : Set (Sym2 V)
  V_E : Set V
  C : SimpleGraph V
  E_plus_ncard : E_plus.ncard = 2 * (ℓ - 1)
  E_minus_sub : E_minus ⊆ C₀.edgeSet
  E_plus_disj_C₀ : Disjoint E_plus C₀.edgeSet
  E_plus_disj_E_minus : Disjoint E_plus E_minus
  V_E_eq_plus : V_E = edgeVerts E_plus
  V_E_eq_minus : V_E = edgeVerts E_minus
  C_ham : IsHamiltonCycle (G ⊔ fromEdgeSet E_plus) C
  C_edgeSet : C.edgeSet = (C₀.edgeSet \ E_minus) ∪ E_plus
  z : Fin (ℓ - 1) → V
  w : Fin (ℓ - 1) → V
  u : Fin (ℓ - 1) → V
  v : Fin (ℓ - 1) → V
  hzw_ne : ∀ i, z i ≠ w i
  huv_ne : ∀ i, u i ≠ v i
  hE_plus_eq : E_plus = Set.range (fun i ↦ s(z i, u i)) ∪ Set.range (fun i ↦ s(w i, v i))
  hE_minus_eq : E_minus = Set.range (fun i ↦ s(z i, w i)) ∪ Set.range (fun i ↦ s(u i, v i))
  hePlus_inj : ∀ i j, i ≠ j →
    s(z i, u i) ≠ s(z j, u j) ∧ s(z i, u i) ≠ s(w j, v j) ∧ s(w i, v i) ≠ s(w j, v j)

private def SpliceInv {V : Type*} (C₀ F : SimpleGraph V) (ℓ t : ℕ)
    (z w u v : Fin t → V) : Prop :=
  (∀ q : V, (F.neighborSet q).ncard = 2) ∧ cycleCount F + t = ℓ ∧
  (∀ x y : V, C₀.Reachable x y → F.Reachable x y) ∧
  (∀ i : Fin t, s(z i, w i) ∈ C₀.edgeSet ∧ s(u i, v i) ∈ C₀.edgeSet ∧ z i ≠ w i ∧ u i ≠ v i) ∧
  (let Ep := Set.range (fun i ↦ s(z i, u i)) ∪ Set.range (fun i ↦ s(w i, v i))
   let Em := Set.range (fun i ↦ s(z i, w i)) ∪ Set.range (fun i ↦ s(u i, v i))
   F.edgeSet = (C₀.edgeSet \ Em) ∪ Ep ∧
   Disjoint Ep C₀.edgeSet ∧ Ep.ncard = 2 * t ∧ Em.ncard = 2 * t ∧
   (∀ i j : Fin t, i ≠ j →
     s(z i, u i) ≠ s(z j, u j) ∧ s(z i, u i) ≠ s(w j, v j) ∧ s(w i, v i) ≠ s(w j, v j))) ∧
  (∀ K : F.ConnectedComponent, 2 ≤ (C₀.edgeSet ∩ {e ∈ F.edgeSet | ∀ q ∈ e, q ∈ K.supp}).ncard)

private lemma exists_spliceSetup_step {V : Type*} [Finite V] (C₀ F : SimpleGraph V)
    (ℓ t : ℕ) (ht : t + 1 ≤ ℓ - 1) (z w u v : Fin t → V)
    (hInv : SpliceInv C₀ F ℓ t z w u v) :
    ∃ (F' : SimpleGraph V) (z' w' u' v' : Fin (t + 1) → V),
      SpliceInv C₀ F' ℓ (t + 1) z' w' u' v' := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hF_deg, hF_cnt, hF_reach, hF_mem,
    ⟨hF_edge, hF_disj, hEp_card, hEm_card, hF_inj⟩, hF_2edges⟩ := hInv
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have h2_comp : 2 ≤ Fintype.card F.ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card, ← cycleCount_def]; omega
  obtain ⟨K₁, K₂, hK_ne⟩ :=
    Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card F.ConnectedComponent)
  obtain ⟨e₁, he₁C₀, he₁F, he₁K⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (hF_2edges K₁)))
  obtain ⟨e₂, he₂C₀, he₂F, he₂K⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (hF_2edges K₂)))
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have haK : F.connectedComponentMk a = K₁ := he₁K a (Sym2.mem_mk_left a b)
  have hcK : F.connectedComponentMk c = K₂ := he₂K c (Sym2.mem_mk_left c d)
  have hacK : F.connectedComponentMk a ≠ F.connectedComponentMk c := haK ▸ hcK ▸ hK_ne
  obtain ⟨hF'_deg, hF'_edge, _, hF'_reach, _, hF'_cnt⟩ :=
    splice_merge_two F hF_deg a b c d he₁F he₂F hacK
  let F' := (F.deleteEdges {s(a, b), s(c, d)}) ⊔ fromEdgeSet {s(a, c), s(b, d)}
  let z' : Fin (t + 1) → V := Fin.snoc z a
  let w' : Fin (t + 1) → V := Fin.snoc w b
  let u' : Fin (t + 1) → V := Fin.snoc u c
  let v' : Fin (t + 1) → V := Fin.snoc v d
  let Ep := Set.range (fun i ↦ s(z i, u i)) ∪ Set.range (fun i ↦ s(w i, v i))
  let Em := Set.range (fun i ↦ s(z i, w i)) ∪ Set.range (fun i ↦ s(u i, v i))
  let Ep' := Set.range (fun i ↦ s(z' i, u' i)) ∪ Set.range (fun i ↦ s(w' i, v' i))
  let Em' := Set.range (fun i ↦ s(z' i, w' i)) ∪ Set.range (fun i ↦ s(u' i, v' i))
  have hEp'_eq : Ep' = insert s(a, c) (insert s(b, d) Ep) := by
    ext e; simp only [Ep', Ep, Set.mem_union, Set.mem_range, Set.mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine Fin.lastCases (by simp [z', u']) (fun j ↦ ?_) i
        simp only [z', u', Fin.snoc_castSucc]; exact .inr (.inr (.inl ⟨j, rfl⟩))
      · refine Fin.lastCases (by simp [w', v']) (fun j ↦ ?_) i
        simp only [w', v', Fin.snoc_castSucc]; exact .inr (.inr (.inr ⟨j, rfl⟩))
    · rintro (rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩) <;>
        solve | (refine .inl ⟨Fin.last t, ?_⟩; simp [z', u'])
              | (refine .inr ⟨Fin.last t, ?_⟩; simp [w', v'])
              | (refine .inl ⟨j.castSucc, ?_⟩; simp [z', u'])
              | (refine .inr ⟨j.castSucc, ?_⟩; simp [w', v'])
  have hEm'_eq : Em' = insert s(a, b) (insert s(c, d) Em) := by
    ext e; simp only [Em', Em, Set.mem_union, Set.mem_range, Set.mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine Fin.lastCases (by simp [z', w']) (fun j ↦ ?_) i
        simp only [z', w', Fin.snoc_castSucc]; exact .inr (.inr (.inl ⟨j, rfl⟩))
      · refine Fin.lastCases (by simp [u', v']) (fun j ↦ ?_) i
        simp only [u', v', Fin.snoc_castSucc]; exact .inr (.inr (.inr ⟨j, rfl⟩))
    · rintro (rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩) <;>
        solve | (refine .inl ⟨Fin.last t, ?_⟩; simp [z', w'])
              | (refine .inr ⟨Fin.last t, ?_⟩; simp [u', v'])
              | (refine .inl ⟨j.castSucc, ?_⟩; simp [z', w'])
              | (refine .inr ⟨j.castSucc, ?_⟩; simp [u', v'])
  have hac_not_C₀ : s(a, c) ∉ C₀.edgeSet := fun h ↦
    hacK (ConnectedComponent.sound (hF_reach _ _ (C₀.mem_edgeSet.mp h).reachable))
  have hbd_not_C₀ : s(b, d) ∉ C₀.edgeSet := fun h ↦
    hacK ((ConnectedComponent.sound (F.mem_edgeSet.mp he₁F).reachable).trans
      ((ConnectedComponent.sound (hF_reach _ _ (C₀.mem_edgeSet.mp h).reachable)).trans
        (ConnectedComponent.sound (F.mem_edgeSet.mp he₂F).reachable).symm))
  have hEp'_disj : Disjoint Ep' C₀.edgeSet := by
    rw [hEp'_eq, Set.disjoint_insert_left, Set.disjoint_insert_left]
    exact ⟨hac_not_C₀, hbd_not_C₀, hF_disj⟩
  have hEp_sub_F : Ep ⊆ F.edgeSet := by rw [hF_edge]; exact Set.subset_union_right
  have hac_not_Ep' : s(a, c) ∉ Ep := fun h ↦ by
    have hF_ac : F.Adj a c := F.mem_edgeSet.mp (hEp_sub_F h)
    exact hacK (ConnectedComponent.sound hF_ac.reachable)
  have hbd_not_Ep' : s(b, d) ∉ Ep := fun h ↦ by
    have hF_bd : F.Adj b d := F.mem_edgeSet.mp (hEp_sub_F h)
    exact hacK ((ConnectedComponent.sound (F.mem_edgeSet.mp he₁F).reachable).trans
      ((ConnectedComponent.sound hF_bd.reachable).trans
        (ConnectedComponent.sound (F.mem_edgeSet.mp he₂F).reachable).symm))
  have hac_ne_bd : s(a, c) ≠ s(b, d) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hab_eq, _⟩ | ⟨had_eq, _⟩
    · exact (F.mem_edgeSet.mp he₁F).ne hab_eq
    · exact hacK (had_eq ▸ (ConnectedComponent.sound (F.mem_edgeSet.mp he₂F).reachable).symm)
  have hab_ne_cd : s(a, b) ≠ s(c, d) := fun h ↦
    hK_ne (haK.symm.trans (he₂K a (h ▸ Sym2.mem_mk_left a b)))
  have hab_not_Em : s(a, b) ∉ Em := fun h ↦ by
    rcases (hF_edge ▸ he₁F : s(a, b) ∈ (C₀.edgeSet \ Em) ∪ Ep) with ⟨_, hn⟩ | hp
    · exact hn h
    · exact Set.disjoint_left.mp hF_disj hp he₁C₀
  have hcd_not_Em : s(c, d) ∉ Em := fun h ↦ by
    rcases (hF_edge ▸ he₂F : s(c, d) ∈ (C₀.edgeSet \ Em) ∪ Ep) with ⟨_, hn⟩ | hp
    · exact hn h
    · exact Set.disjoint_left.mp hF_disj hp he₂C₀
  have hEp'_card : Ep'.ncard = 2 * (t + 1) := by
    rw [hEp'_eq, Set.ncard_insert_of_notMem (fun h ↦ by
      rcases h with h | h <;> [exact hac_ne_bd h; exact hac_not_Ep' h]),
      Set.ncard_insert_of_notMem hbd_not_Ep', hEp_card]; omega
  have hEm'_card : Em'.ncard = 2 * (t + 1) := by
    rw [hEm'_eq, Set.ncard_insert_of_notMem (fun h ↦ by
      rcases h with h | h <;> [exact hab_ne_cd h; exact hab_not_Em h]),
      Set.ncard_insert_of_notMem hcd_not_Em, hEm_card]; omega
  have hF'_edge_eq : F'.edgeSet = (C₀.edgeSet \ Em') ∪ Ep' := by
    change ((F.deleteEdges {s(a, b), s(c, d)}) ⊔ fromEdgeSet {s(a, c), s(b, d)}).edgeSet = _
    rw [hF'_edge, hF_edge, hEp'_eq, hEm'_eq]
    ext e; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨⟨hc0, hnotM⟩ | hp, hnot⟩ | (rfl | rfl))
      · refine .inl ⟨hc0, ?_⟩
        rintro (rfl | rfl | hm) <;>
          [exact hnot (.inl rfl); exact hnot (.inr rfl); exact hnotM hm]
      · exact .inr (.inr (.inr hp))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
    · rintro (⟨hc0, hnot⟩ | (rfl | rfl | hp))
      · refine .inl ⟨.inl ⟨hc0, fun hm ↦ hnot (.inr (.inr hm))⟩, ?_⟩
        rintro (rfl | rfl) <;> [exact hnot (.inl rfl); exact hnot (.inr (.inl rfl))]
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · refine .inl ⟨.inr hp, fun h ↦ ?_⟩
        rcases h with rfl | rfl <;>
          [exact Set.disjoint_left.mp hF_disj hp he₁C₀;
           exact Set.disjoint_left.mp hF_disj hp he₂C₀]
  have hcnt' : cycleCount F' + (t + 1) = ℓ := by
    have h1 : cycleCount F' + 1 = cycleCount F := hF'_cnt
    omega
  refine ⟨F', z', w', u', v', hF'_deg, hcnt',
    fun x y hxy ↦ hF'_reach x y (hF_reach x y hxy), ?_,
    ⟨hF'_edge_eq, hEp'_disj, hEp'_card, hEm'_card, ?_⟩, ?_⟩
  · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [z', w', u', v', Fin.snoc_last]
      exact ⟨he₁C₀, he₂C₀, (F.mem_edgeSet.mp he₁F).ne, (F.mem_edgeSet.mp he₂F).ne⟩
    · simp only [z', w', u', v', Fin.snoc_castSucc]; exact hF_mem j
  · intro i j
    refine Fin.lastCases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j
    · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j hij
      have hp : s(z j', u j') ∈ Ep := .inl ⟨j', rfl⟩
      have hq : s(w j', v j') ∈ Ep := .inr ⟨j', rfl⟩
      simp only [z', w', u', v', Fin.snoc_last, Fin.snoc_castSucc]
      exact ⟨fun h ↦ hac_not_Ep' (h ▸ hp), fun h ↦ hac_not_Ep' (h ▸ hq),
        fun h ↦ hbd_not_Ep' (h ▸ hq)⟩
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hij
      · have hp : s(z i', u i') ∈ Ep := .inl ⟨i', rfl⟩
        have hq : s(w i', v i') ∈ Ep := .inr ⟨i', rfl⟩
        simp only [z', w', u', v', Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h ↦ hac_not_Ep' (h.symm ▸ hp), fun h ↦ hbd_not_Ep' (h.symm ▸ hp),
          fun h ↦ hbd_not_Ep' (h.symm ▸ hq)⟩
      · simp only [z', w', u', v', Fin.snoc_castSucc]
        exact hF_inj i' j' (fun h ↦ hij' (congrArg Fin.castSucc h))
  · intro K'
    obtain ⟨x₀, hx₀⟩ := K'.exists_rep
    have hac_F' : F'.Adj a c :=
      Or.inr ⟨.inl rfl, fun h ↦ hacK (congrArg F.connectedComponentMk h)⟩
    by_cases hx_ac : F'.connectedComponentMk x₀ = F'.connectedComponentMk a
    · have hK'_a : K' = F'.connectedComponentMk a := hx₀.symm.trans hx_ac
      have h1 := Set.ncard_sdiff_singleton_of_mem
        (s := C₀.edgeSet ∩ {e ∈ F.edgeSet | ∀ q ∈ e, q ∈ K₁.supp}) ⟨he₁C₀, he₁F, he₁K⟩
      have h2 := Set.ncard_sdiff_singleton_of_mem
        (s := C₀.edgeSet ∩ {e ∈ F.edgeSet | ∀ q ∈ e, q ∈ K₂.supp}) ⟨he₂C₀, he₂F, he₂K⟩
      obtain ⟨e₁', ⟨he₁'C₀, he₁'F, he₁'K⟩, he₁'_ne⟩ := Set.nonempty_of_ncard_ne_zero
        (s := (C₀.edgeSet ∩ {e ∈ F.edgeSet | ∀ q ∈ e, q ∈ K₁.supp}) \ {s(a, b)})
        (by rw [h1]; have := hF_2edges K₁; omega)
      obtain ⟨e₂', ⟨he₂'C₀, he₂'F, he₂'K⟩, he₂'_ne⟩ := Set.nonempty_of_ncard_ne_zero
        (s := (C₀.edgeSet ∩ {e ∈ F.edgeSet | ∀ q ∈ e, q ∈ K₂.supp}) \ {s(c, d)})
        (by rw [h2]; have := hF_2edges K₂; omega)
      simp only [Set.mem_singleton_iff] at he₁'_ne he₂'_ne
      have he₁'_ne_cd : e₁' ≠ s(c, d) := fun h ↦
        hK_ne ((he₁'K c (h ▸ Sym2.mem_mk_left c d)).symm.trans hcK)
      have he₂'_ne_ab : e₂' ≠ s(a, b) := fun h ↦
        hK_ne (haK.symm.trans (he₂'K a (h ▸ Sym2.mem_mk_left a b)))
      have he₁₂_ne : e₁' ≠ e₂' := by
        revert he₁'K; refine Sym2.ind ?_ e₁'; intro q r he₁'K h
        exact hK_ne ((he₁'K q (Sym2.mem_mk_left q r)).symm.trans
          (he₂'K q (h ▸ Sym2.mem_mk_left q r)))
      have hsub : ({e₁', e₂'} : Set (Sym2 V)) ⊆
          C₀.edgeSet ∩ {e ∈ F'.edgeSet | ∀ q ∈ e, q ∈ K'.supp} := by
        rintro e (rfl | rfl)
        · refine ⟨he₁'C₀, hF'_edge ▸ .inl ⟨he₁'F, by simp [he₁'_ne, he₁'_ne_cd]⟩, fun q hq ↦ ?_⟩
          change F'.connectedComponentMk q = K'; rw [hK'_a]
          exact (ConnectedComponent.sound (hF'_reach _ _
            (ConnectedComponent.exact (haK.trans (he₁'K q hq).symm)))).symm
        · refine ⟨he₂'C₀, hF'_edge ▸ .inl ⟨he₂'F, by simp [he₂'_ne_ab, he₂'_ne]⟩, fun q hq ↦ ?_⟩
          change F'.connectedComponentMk q = K'; rw [hK'_a]
          exact (ConnectedComponent.sound (hF'_reach _ _
            (ConnectedComponent.exact (hcK.trans (he₂'K q hq).symm)))).symm.trans
            (ConnectedComponent.sound hac_F'.reachable).symm
      calc 2 = ({e₁', e₂'} : Set (Sym2 V)).ncard := (Set.ncard_pair he₁₂_ne).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    · let K : F.ConnectedComponent := F.connectedComponentMk x₀
      have hK_a : K ≠ K₁ := fun h ↦ hx_ac (ConnectedComponent.sound
        (hF'_reach _ _ (ConnectedComponent.exact (h.trans haK.symm))))
      have hK_c : K ≠ K₂ := fun h ↦ hx_ac ((ConnectedComponent.sound
        (hF'_reach _ _ (ConnectedComponent.exact (h.trans hcK.symm)))).trans
        (ConnectedComponent.sound hac_F'.reachable).symm)
      have hsub : C₀.edgeSet ∩ {e ∈ F.edgeSet | ∀ q ∈ e, q ∈ K.supp} ⊆
          C₀.edgeSet ∩ {e ∈ F'.edgeSet | ∀ q ∈ e, q ∈ K'.supp} := by
        rintro e ⟨heC₀, heF, heK⟩
        have hne1 : e ≠ s(a, b) :=
          fun h ↦ hK_a ((heK a (h ▸ Sym2.mem_mk_left a b)).symm.trans haK)
        have hne2 : e ≠ s(c, d) :=
          fun h ↦ hK_c ((heK c (h ▸ Sym2.mem_mk_left c d)).symm.trans hcK)
        refine ⟨heC₀, hF'_edge ▸ .inl ⟨heF, by simp [hne1, hne2]⟩, fun q hq ↦ ?_⟩
        change F'.connectedComponentMk q = K'; rw [← hx₀]
        exact ConnectedComponent.sound (hF'_reach _ _ (ConnectedComponent.exact (heK q hq)))
      exact (hF_2edges K).trans (Set.ncard_le_ncard hsub (Set.toFinite _))

private lemma exists_spliceSetup {V : Type*} [Finite V] {G C₀ : SimpleGraph V}
    (hC₀ : IsTwoFactor G C₀) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hcnt : cycleCount C₀ = ℓ) :
    Nonempty (SpliceSetup V G C₀ ℓ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hind : ∀ t : ℕ, t ≤ ℓ - 1 →
      ∃ (F : SimpleGraph V) (z w u v : Fin t → V), SpliceInv C₀ F ℓ t z w u v := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨C₀, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
        fun q ↦ ?_, by simpa using hcnt, fun _ _ h ↦ h, fun i ↦ i.elim0, by simp, ?_⟩
      · rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
          SimpleGraph.card_neighborFinset_eq_degree]
        exact hC₀.isRegularOfDegree q
      · intro K
        obtain ⟨hL, ⟨e⟩⟩ := exists_cycleGraph_iso_of_isRegularOfDegree_two hC₀.isRegularOfDegree K
        have : NeZero (Nat.card K.supp) := ⟨by omega⟩
        let f : Fin (Nat.card K.supp) → Sym2 V := fun i ↦ s((e i).1, (e (i + 1)).1)
        have hf_sub : Set.range f ⊆ C₀.edgeSet ∩ {e' ∈ C₀.edgeSet | ∀ q ∈ e', q ∈ K.supp} := by
          rintro _ ⟨i, rfl⟩
          have hadj : C₀.Adj (e i).1 (e (i + 1)).1 :=
            e.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one hL i)
          refine ⟨hadj, hadj, fun q hq ↦ ?_⟩
          rcases Sym2.mem_iff.mp hq with rfl | rfl <;> exact (e _).2
        have h1val : (1 : Fin (Nat.card K.supp)).val = 1 := by
          rw [Fin.val_one' (n := Nat.card K.supp), Nat.mod_eq_of_lt (by omega)]
        have hf_inj : Function.Injective f := by
          intro i j hij; dsimp only [f] at hij; rw [Sym2.eq_iff] at hij
          rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact e.injective (Subtype.ext h1)
          · have hi1 : i + 1 = j := e.injective (Subtype.ext h2)
            have hj1 : j + 1 = i := e.injective (Subtype.ext h1.symm)
            have h20 : (1 : Fin (Nat.card K.supp)) + 1 = 0 := by
              calc (1 : Fin (Nat.card K.supp)) + 1 = (i + 1 + 1) - i := by abel
                _ = (j + 1) - i := by rw [hi1]
                _ = i - i := by rw [hj1]
                _ = 0 := sub_self _
            have hv := congrArg Fin.val h20
            rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
        calc 2 ≤ Nat.card K.supp := by omega
          _ = (Set.range f).ncard := by rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
          _ ≤ _ := Set.ncard_le_ncard hf_sub (Set.toFinite _)
    | succ t ih =>
      intro ht
      obtain ⟨F, z, w, u, v, hInv⟩ := ih (by omega)
      exact exists_spliceSetup_step C₀ F ℓ t ht z w u v hInv
  obtain ⟨F, z, w, u, v, hF_deg, hF_cnt, _, hF_mem, ⟨hF_edge, hF_disj, hEp_card, _, hF_inj⟩, _⟩ :=
    hind (ℓ - 1) (le_refl _)
  let Ep := Set.range (fun i ↦ s(z i, u i)) ∪ Set.range (fun i ↦ s(w i, v i))
  let Em := Set.range (fun i ↦ s(z i, w i)) ∪ Set.range (fun i ↦ s(u i, v i))
  have hEm_sub : Em ⊆ C₀.edgeSet := by
    rintro e (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> [exact (hF_mem i).1; exact (hF_mem i).2.1]
  have hF_le : F ≤ G ⊔ fromEdgeSet Ep := fun x y hxy ↦ by
    rcases (hF_edge ▸ F.mem_edgeSet.mpr hxy : s(x, y) ∈ (C₀.edgeSet \ Em) ∪ Ep) with ⟨hc0, _⟩ | hp
    · exact Or.inl (hC₀.le (C₀.mem_edgeSet.mp hc0))
    · exact Or.inr ⟨hp, hxy.ne⟩
  have hF_reg : F.IsRegularOfDegree 2 := fun q ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; exact hF_deg q
  have hF_ham : IsHamiltonCycle (G ⊔ fromEdgeSet Ep) F := by
    rw [isHamiltonCycle_iff, isHamiltonCycleOn_iff_isRegularOfDegree]
    exact ⟨hF_le, cycleCount_eq_one_iff_connected.mp (by omega), hF_reg⟩
  have hV_E_eq : edgeVerts Ep = edgeVerts Em := by
    ext q; simp only [Ep, Em, mem_edgeVerts_iff, Set.mem_union, Set.mem_range]
    constructor <;> rintro ⟨e, ⟨i, rfl⟩ | ⟨i, rfl⟩, hq⟩ <;>
      rcases Sym2.mem_iff.mp hq with rfl | rfl <;>
      first | exact ⟨_, .inl ⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩
            | exact ⟨_, .inl ⟨i, rfl⟩, Sym2.mem_mk_right _ _⟩
            | exact ⟨_, .inr ⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩
            | exact ⟨_, .inr ⟨i, rfl⟩, Sym2.mem_mk_right _ _⟩
  exact ⟨⟨Em, Ep, edgeVerts Ep, F, hEp_card, hEm_sub, hF_disj,
    hF_disj.mono_right hEm_sub, rfl, hV_E_eq, hF_ham, hF_edge, z, w, u, v,
    fun i ↦ (hF_mem i).2.2.1, fun i ↦ (hF_mem i).2.2.2, rfl, rfl, hF_inj⟩⟩

private lemma splice_unsplice_step {V : Type*} [Fintype V] {G C₀ : SimpleGraph V}
    (hC₀ : IsTwoFactor G C₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (S : SpliceSetup V G C₀ ℓ)
    {C' : SimpleGraph V} (hC' : IsHamiltonCycle (G ⊔ fromEdgeSet S.E_plus) C')
    (hE₀ : {e ∈ S.C.edgeSet | ∃ x ∈ S.V_E, x ∈ e} ⊆ C'.edgeSet) :
    let E₀ := {e ∈ S.C.edgeSet | ∃ x ∈ S.V_E, x ∈ e}
    let C'' := (C'.deleteEdges S.E_plus) ⊔ fromEdgeSet S.E_minus
    IsTwoFactor G C'' ∧ cycleCount C'' ≤ ℓ ∧
      (implantedC4Graph (G ⊔ fromEdgeSet S.E_plus) C').edgeSet.ncard ≤
        (implantedC4Graph G C'').edgeSet.ncard + E₀.ncard * Fintype.card V := by
  classical
  let E₀ : Set (Sym2 V) := {e ∈ S.C.edgeSet | ∃ x ∈ S.V_E, x ∈ e}
  let G' : SimpleGraph V := G ⊔ fromEdgeSet S.E_plus
  let C'' : SimpleGraph V := (C'.deleteEdges S.E_plus) ⊔ fromEdgeSet S.E_minus
  have hC_deg : S.C.IsRegularOfDegree 2 :=
    (isHamiltonCycleOn_iff_isRegularOfDegree.mp S.C_ham.isHamiltonCycleOn).2
  have hC'_deg : C'.IsRegularOfDegree 2 :=
    (isHamiltonCycleOn_iff_isRegularOfDegree.mp hC'.isHamiltonCycleOn).2
  have hadj_VE : ∀ {a : V}, a ∈ S.V_E → ∀ b : V, C'.Adj a b ↔ S.C.Adj a b := fun ha b ↦
    (adj_iff_of_subset_two_regular hC_deg hC'_deg (fun w hw ↦
      C'.mem_edgeSet.mp (hE₀ ⟨S.C.mem_edgeSet.mpr hw, _, ha, Sym2.mem_mk_left _ _⟩)) b).symm
  have hE_plus_sub_C' : S.E_plus ⊆ C'.edgeSet := fun e he ↦ by
    apply hE₀; induction e using Sym2.ind with | _ a b =>
    exact ⟨S.C_edgeSet ▸ Or.inr he, a, S.V_E_eq_plus ▸ ⟨s(a, b), he, Sym2.mem_mk_left a b⟩,
      Sym2.mem_mk_left a b⟩
  have hC''_le : C'' ≤ G := fun a b hab ↦ by
    rcases hab with hab' | ⟨hm, _⟩
    · rw [SimpleGraph.deleteEdges_adj] at hab'
      rcases hC'.le hab'.1 with hG | ⟨hp, _⟩ <;> [exact hG; exact False.elim (hab'.2 hp)]
    · exact hC₀.le (C₀.mem_edgeSet.mp (S.E_minus_sub hm))
  have hC''_deg : C''.IsRegularOfDegree 2 := fun a ↦ by
    by_cases ha : a ∈ S.V_E
    · have hnb : C''.neighborFinset a = C₀.neighborFinset a := by
        ext b; rw [mem_neighborFinset, mem_neighborFinset]
        dsimp only [C'']
        rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
          hadj_VE ha b]
        have hC_eq : S.C.Adj a b ↔ (C₀.Adj a b ∧ s(a, b) ∉ S.E_minus) ∨ s(a, b) ∈ S.E_plus := by
          have := Set.ext_iff.mp S.C_edgeSet s(a, b)
          simpa only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff] using this
        rw [hC_eq]
        constructor
        · rintro (⟨⟨h0, _⟩ | hp, hnp⟩ | ⟨hm, _⟩)
          · exact h0
          · exact False.elim (hnp hp)
          · exact C₀.mem_edgeSet.mp (S.E_minus_sub hm)
        · intro h0; by_cases hm : s(a, b) ∈ S.E_minus
          · exact .inr ⟨hm, h0.ne⟩
          · exact .inl ⟨.inl ⟨h0, hm⟩, fun hp ↦
              Set.disjoint_left.mp S.E_plus_disj_C₀ hp (C₀.mem_edgeSet.mpr h0)⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hC₀.isRegularOfDegree a
    · have hnb : C''.neighborFinset a = C'.neighborFinset a := by
        ext b; rw [mem_neighborFinset, mem_neighborFinset]; dsimp only [C'']
        rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
        constructor
        · rintro (⟨h', _⟩ | ⟨hm, _⟩)
          · exact h'
          · exact False.elim (ha (S.V_E_eq_minus ▸ ⟨s(a, b), hm, Sym2.mem_mk_left a b⟩))
        · exact fun h' ↦ .inl ⟨h', fun hp ↦
            ha (S.V_E_eq_plus ▸ ⟨s(a, b), hp, Sym2.mem_mk_left a b⟩)⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact hC'_deg a
  have hC''_2f : IsTwoFactor G C'' := IsTwoFactor.of_isRegularOfDegree hC''_le hC''_deg
  let m : ℕ := ℓ - 1
  let EpP (t : ℕ) : Set (Sym2 V) :=
    {e | ∃ i : Fin m, i.1 < t ∧ (e = s(S.z i, S.u i) ∨ e = s(S.w i, S.v i))}
  let EmP (t : ℕ) : Set (Sym2 V) :=
    {e | ∃ i : Fin m, i.1 < t ∧ (e = s(S.z i, S.w i) ∨ e = s(S.u i, S.v i))}
  have hEpP_mem : ∀ t ≤ m, ∀ e, e ∈ EpP t ↔
      ∃ i : Fin m, i.1 < t ∧ (e = s(S.z i, S.u i) ∨ e = s(S.w i, S.v i)) :=
    fun _ _ _ ↦ Iff.rfl
  have hEmP_mem : ∀ t ≤ m, ∀ e, e ∈ EmP t ↔
      ∃ i : Fin m, i.1 < t ∧ (e = s(S.z i, S.w i) ∨ e = s(S.u i, S.v i)) :=
    fun _ _ _ ↦ Iff.rfl
  let F (t : ℕ) : SimpleGraph V := (C' ⊔ fromEdgeSet (EmP t)).deleteEdges (EpP t)
  have hF0 : F 0 = C' := by ext a b; simp [F, EpP, EmP]
  have hFm : F m = C'' := by
    have hEp : EpP m = S.E_plus := by
      ext e; rw [hEpP_mem m (le_refl m), S.hE_plus_eq]
      simp only [Fin.isLt, true_and, Set.mem_union, Set.mem_range, exists_or, eq_comm]; rfl
    have hEm : EmP m = S.E_minus := by
      ext e; rw [hEmP_mem m (le_refl m), S.hE_minus_eq]
      simp only [Fin.isLt, true_and, Set.mem_union, Set.mem_range, exists_or, eq_comm]; rfl
    ext a b; dsimp only [F, C'']; rw [hEp, hEm]
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨h1 | h2, hnp⟩ <;> [exact .inl ⟨h1, hnp⟩; exact .inr h2]
    · rintro (⟨h1, hnp⟩ | ⟨hm, hne⟩)
      · exact ⟨.inl h1, hnp⟩
      · exact ⟨.inr ⟨hm, hne⟩, fun hp ↦ Set.disjoint_left.mp S.E_plus_disj_E_minus hp hm⟩
  have hF_step : ∀ t : ℕ, t < m → cycleCount (F (t + 1)) ≤ cycleCount (F t) + 1 := by
    intro t ht
    let i : Fin m := ⟨t, ht⟩
    have hEp_sub : EpP t ⊆ S.E_plus := fun e he ↦ by
      rcases (hEpP_mem t (by omega) e).mp he with ⟨j, _, h | h⟩ <;>
        rw [S.hE_plus_eq, h] <;> [exact .inl ⟨j, rfl⟩; exact .inr ⟨j, rfl⟩]
    have hEm_i1 : s(S.z i, S.w i) ∈ S.E_minus := S.hE_minus_eq ▸ .inl ⟨i, rfl⟩
    have hEm_i2 : s(S.u i, S.v i) ∈ S.E_minus := S.hE_minus_eq ▸ .inr ⟨i, rfl⟩
    have hEp_i1 : s(S.z i, S.u i) ∈ S.E_plus := S.hE_plus_eq ▸ .inl ⟨i, rfl⟩
    have hEp_i2 : s(S.w i, S.v i) ∈ S.E_plus := S.hE_plus_eq ▸ .inr ⟨i, rfl⟩
    have hdisj_i : ∀ p ∈ ({s(S.z i, S.w i), s(S.u i, S.v i)} : Set (Sym2 V)), p ∉ EpP t := by
      rintro p (rfl | rfl) hp
      · exact Set.disjoint_left.mp S.E_plus_disj_E_minus (hEp_sub hp) hEm_i1
      · exact Set.disjoint_left.mp S.E_plus_disj_E_minus (hEp_sub hp) hEm_i2
    have hF_eq : F (t + 1) = ((F t) ⊔ fromEdgeSet {s(S.z i, S.w i), s(S.u i, S.v i)}).deleteEdges
        {s(S.z i, S.u i), s(S.w i, S.v i)} := by
      have hEp_s : EpP (t + 1) = insert s(S.z i, S.u i) (insert s(S.w i, S.v i) (EpP t)) := by
        ext e; simp only [EpP, Set.mem_ofPred_eq, Set.mem_insert_iff, Nat.lt_succ_iff_lt_or_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj | hj, h | h⟩
          · exact .inr (.inr ⟨j, hj, .inl h⟩)
          · exact .inr (.inr ⟨j, hj, .inr h⟩)
          · obtain rfl : j = i := Fin.ext hj; exact .inl h
          · obtain rfl : j = i := Fin.ext hj; exact .inr (.inl h)
        · rintro (rfl | rfl | ⟨j, hj, h⟩) <;>
            [exact ⟨i, .inr rfl, .inl rfl⟩; exact ⟨i, .inr rfl, .inr rfl⟩; exact ⟨j, .inl hj, h⟩]
      have hEm_s : EmP (t + 1) = insert s(S.z i, S.w i) (insert s(S.u i, S.v i) (EmP t)) := by
        ext e; simp only [EmP, Set.mem_ofPred_eq, Set.mem_insert_iff, Nat.lt_succ_iff_lt_or_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj | hj, h | h⟩
          · exact .inr (.inr ⟨j, hj, .inl h⟩)
          · exact .inr (.inr ⟨j, hj, .inr h⟩)
          · obtain rfl : j = i := Fin.ext hj; exact .inl h
          · obtain rfl : j = i := Fin.ext hj; exact .inr (.inl h)
        · rintro (rfl | rfl | ⟨j, hj, h⟩) <;>
            [exact ⟨i, .inr rfl, .inl rfl⟩; exact ⟨i, .inr rfl, .inr rfl⟩; exact ⟨j, .inl hj, h⟩]
      ext a b; dsimp only [F]; rw [hEp_s, hEm_s]
      simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1 | ⟨hm | hm | hm, hne⟩, hnot⟩
        · exact ⟨.inl ⟨.inl h1, fun h ↦ hnot (.inr (.inr h))⟩,
          fun h ↦ by rcases h with h | h <;> tauto⟩
        · exact ⟨.inr ⟨.inl hm, hne⟩, fun h ↦ by rcases h with h | h <;> exact hnot (by tauto)⟩
        · exact ⟨.inr ⟨.inr hm, hne⟩, fun h ↦ by rcases h with h | h <;> exact hnot (by tauto)⟩
        · exact ⟨.inl ⟨.inr ⟨hm, hne⟩, fun h ↦ hnot (.inr (.inr h))⟩,
          fun h ↦ by rcases h with h | h <;> tauto⟩
      · rintro ⟨⟨h1 | h2, hnt⟩ | ⟨hm, hne⟩, hni⟩
        · exact ⟨.inl h1, fun h ↦ by rcases h with h | h | h <;> tauto⟩
        · exact ⟨.inr ⟨.inr (.inr h2.1), h2.2⟩, fun h ↦ by rcases h with h | h | h <;> tauto⟩
        · refine ⟨.inr ⟨by rcases hm with hm | hm <;> [exact .inl hm; exact .inr (.inl hm)], hne⟩,
          ?_⟩
          rintro (h | h | h)
          · exact hni (.inl h)
          · exact hni (.inr h)
          · exact hdisj_i s(a, b) hm h
    have hadj_zu : (F t).Adj (S.z i) (S.u i) := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨.inl (C'.mem_edgeSet.mp (hE_plus_sub_C' hEp_i1)), fun hmem ↦ ?_⟩
      rcases (hEpP_mem t (by omega) _).mp hmem with ⟨j, hj, h1 | h2⟩
      · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
        exact (S.hePlus_inj i j hij).1 h1
      · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
        exact (S.hePlus_inj i j hij).2.1 h2
    have hadj_wv : (F t).Adj (S.w i) (S.v i) := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨.inl (C'.mem_edgeSet.mp (hE_plus_sub_C' hEp_i2)), fun hmem ↦ ?_⟩
      rcases (hEpP_mem t (by omega) _).mp hmem with ⟨j, hj, h1 | h2⟩
      · have hij : j ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
        exact (S.hePlus_inj j i hij).2.1 h1.symm
      · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i] at this; omega
        exact (S.hePlus_inj i j hij).2.2 h2
    rw [hF_eq]
    exact cycleCount_switch_le_add_one (F t) (S.z i) (S.w i) (S.u i) (S.v i)
      hadj_zu hadj_wv (S.hzw_ne i) (S.huv_ne i)
      (fun h ↦ Set.disjoint_left.mp S.E_plus_disj_E_minus hEp_i1 (h ▸ hEm_i1))
      (fun h ↦ Set.disjoint_left.mp S.E_plus_disj_E_minus hEp_i2 (h ▸ hEm_i1))
      (fun h ↦ Set.disjoint_left.mp S.E_plus_disj_E_minus hEp_i1 (h ▸ hEm_i2))
      (fun h ↦ Set.disjoint_left.mp S.E_plus_disj_E_minus hEp_i2 (h ▸ hEm_i2))
  have hcycle_le : ∀ t : ℕ, t ≤ m → cycleCount (F t) ≤ 1 + t := by
    intro t; induction t with
    | zero => intro _; rw [hF0, cycleCount_eq_one_iff_connected.mpr hC'.isHamiltonCycleOn.1]
    | succ t ih => intro ht; have := hF_step t (by omega); have := ih (by omega); omega
  have hC''_cnt : cycleCount C'' ≤ ℓ := by
    have := hcycle_le m (le_refl m); rw [hFm] at this; omega
  let E_surv : Set (Sym2 V) := C'.edgeSet \ E₀
  have hsurv_no_VE : ∀ e ∈ E_surv, ∀ x ∈ e, x ∉ S.V_E := by
    intro e ⟨heC', he_not⟩ x hxe hxV; apply he_not; refine ⟨?_, x, hxV, hxe⟩
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact S.C.mem_edgeSet.mpr ((hadj_VE hxV b).mp (C'.mem_edgeSet.mp heC'))
    · exact S.C.mem_edgeSet.mpr ((hadj_VE hxV a).mp (C'.mem_edgeSet.mp heC').symm).symm
  have himp_surv : implantedC4InduceCount G' C' E_surv ≤
    (implantedC4Graph G C'').edgeSet.ncard := by
    rw [← implantedC4InduceCount_edgeSet, implantedC4InduceCount_eq_ncard_pairs,
      implantedC4InduceCount_eq_ncard_pairs]
    refine ncard_le_ncard ?_ (Set.toFinite _)
    rintro p ⟨e₁, he₁, e₂, he₂, rfl, he₁C', he₂C', hdisj, a, b, c, d, he₁_eq, he₂_eq, hbc, hda⟩
    have ha_not : a ∉ S.V_E := hsurv_no_VE e₁ he₁ a (he₁_eq ▸ Sym2.mem_mk_left a b)
    have hb_not : b ∉ S.V_E := hsurv_no_VE e₁ he₁ b (he₁_eq ▸ Sym2.mem_mk_right a b)
    have hc_not : c ∉ S.V_E := hsurv_no_VE e₂ he₂ c (he₂_eq ▸ Sym2.mem_mk_left c d)
    have hd_not : d ∉ S.V_E := hsurv_no_VE e₂ he₂ d (he₂_eq ▸ Sym2.mem_mk_right c d)
    have he₁C'' : e₁ ∈ C''.edgeSet := by
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      exact Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨C'.mem_edgeSet.mp he₁C',
        fun hp ↦ ha_not (S.V_E_eq_plus ▸ ⟨_, hp, he₁_eq ▸ Sym2.mem_mk_left a b⟩)⟩)
    have he₂C'' : e₂ ∈ C''.edgeSet := by
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      exact Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨C'.mem_edgeSet.mp he₂C',
        fun hp ↦ hc_not (S.V_E_eq_plus ▸ ⟨_, hp, he₂_eq ▸ Sym2.mem_mk_left c d⟩)⟩)
    refine ⟨e₁, he₁C'', e₂, he₂C'', rfl, he₁C'', he₂C'', hdisj, a, b, c, d, he₁_eq, he₂_eq,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rcases hbc.1 with h | ⟨hp, _⟩
      · exact h
      · exact False.elim (hb_not (S.V_E_eq_plus ▸ ⟨s(b, c), hp, Sym2.mem_mk_left b c⟩))
    · rintro (h | ⟨hm, _⟩)
      · exact hbc.2 h.1
      · exact hb_not (S.V_E_eq_minus ▸ ⟨s(b, c), hm, Sym2.mem_mk_left b c⟩)
    · rcases hda.1 with h | ⟨hp, _⟩
      · exact h
      · exact False.elim (hd_not (S.V_E_eq_plus ▸ ⟨s(d, a), hp, Sym2.mem_mk_left d a⟩))
    · rintro (h | ⟨hm, _⟩)
      · exact hda.2 h.1
      · exact hd_not (S.V_E_eq_minus ▸ ⟨s(d, a), hm, Sym2.mem_mk_left d a⟩)
  have himp_split : (implantedC4Graph G' C').edgeSet.ncard ≤
      implantedC4InduceCount G' C' E_surv + E₀.ncard * Fintype.card V := by
    rw [← implantedC4InduceCount_edgeSet, implantedC4InduceCount_eq_ncard_pairs,
      implantedC4InduceCount_eq_ncard_pairs]
    let P_surv : Set (Sym2 (Sym2 V)) :=
      {p | ∃ e₁ ∈ E_surv, ∃ e₂ ∈ E_surv, p = s(e₁, e₂) ∧ IsImplantedC4Pair G' C' e₁ e₂}
    let P_bad : Set (Sym2 (Sym2 V)) :=
      ↑((E₀.toFinset ×ˢ C'.edgeSet.toFinset).image (fun q : Sym2 V × Sym2 V ↦ s(q.1, q.2)))
    have hsub_all : {p : Sym2 (Sym2 V) | ∃ e₁ ∈ C'.edgeSet, ∃ e₂ ∈ C'.edgeSet,
        p = s(e₁, e₂) ∧ IsImplantedC4Pair G' C' e₁ e₂} ⊆ P_surv ∪ P_bad := by
      rintro p ⟨e₁, he₁, e₂, he₂, rfl, himp⟩
      by_cases h1 : e₁ ∈ E₀
      · right; simp only [P_bad, Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod]
        exact ⟨(e₁, e₂), ⟨Set.mem_toFinset.mpr h1, Set.mem_toFinset.mpr he₂⟩, rfl⟩
      · by_cases h2 : e₂ ∈ E₀
        · right; simp only [P_bad, Finset.coe_image, Finset.coe_product, Set.mem_image,
          Set.mem_prod]
          exact ⟨(e₂, e₁), ⟨Set.mem_toFinset.mpr h2, Set.mem_toFinset.mpr he₁⟩, Sym2.eq_swap⟩
        · left; exact ⟨e₁, ⟨he₁, h1⟩, e₂, ⟨he₂, h2⟩, rfl, himp⟩
    have hbad_le : P_bad.ncard ≤ E₀.ncard * Fintype.card V := by
      rw [Set.ncard_coe_finset]
      calc ((E₀.toFinset ×ˢ C'.edgeSet.toFinset).image (fun q : Sym2 V × Sym2 V ↦ s(q.1, q.2))).card
          ≤ (E₀.toFinset ×ˢ C'.edgeSet.toFinset).card := Finset.card_image_le
        _ = E₀.toFinset.card * C'.edgeSet.toFinset.card := Finset.card_product _ _
        _ = E₀.ncard * C'.edgeSet.ncard := by
          rw [← Set.ncard_coe_finset E₀.toFinset, Set.coe_toFinset,
            ← Set.ncard_coe_finset C'.edgeSet.toFinset, Set.coe_toFinset]
        _ = E₀.ncard * Fintype.card V := by rw [hC'.isHamiltonCycleOn.ncard_edgeSet]
    exact (Set.ncard_le_ncard hsub_all (Set.toFinite _)).trans
      ((Set.ncard_union_le P_surv P_bad).trans (Nat.add_le_add_left hbad_le _))
  change IsTwoFactor G C'' ∧ cycleCount C'' ≤ ℓ ∧
    (implantedC4Graph G' C').edgeSet.ncard ≤
      (implantedC4Graph G C'').edgeSet.ncard + E₀.ncard * Fintype.card V
  exact ⟨hC''_2f, hC''_cnt, by omega⟩

end SpliceCycles

/-! ### Section 3: Main Theorems -/

section MainTheorems

/-- **Theorem 1** (`thm:main`, `main.tex:404-408`): For every `δ ∈ (0, 1]`, there exist `ε > 0`
and `n₀ : ℕ` such that every `n`-vertex graph `G` (`n ≥ n₀`) with minimum degree
`δ(G) ≥ n ^ (1 - ε)` that contains a `2`-factor with at most `k` cycles
(`1 ≤ k ≤ ⌊n ^ (1 - δ)⌋`) also contains a `2`-factor with exactly `k` cycles. -/
theorem two_factor_exact_cycles (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (k : ℕ),
      n₀ ≤ Fintype.card V →
      (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.minDegree : ℝ) →
      1 ≤ k →
      k ≤ Nat.floor ((Fintype.card V : ℝ) ^ (1 - δ)) →
      HasTwoFactorAtMostCycles G k →
      HasTwoFactorWithCycles G k := by
  obtain ⟨η₀, hη₀_pos, hswitch⟩ := lm_switch δ hδ0 hδ1
  let η : ℝ := min (η₀ / 2) (δ / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (by linarith)
  have h2η_pos : 0 < 2 * η := by linarith
  have h2η_le : 2 * η ≤ η₀ := by have : η ≤ η₀ / 2 := min_le_left _ _; linarith
  have hδ_gap : 0 < δ - 2 * η := by have : η ≤ δ / 4 := min_le_right _ _; linarith
  obtain ⟨ε₀, hε₀_pos, himpl⟩ := exists_hamiltonCycle_many_implantedC4_minDegree η hη_pos hη_le1
  obtain ⟨n_stage, hn_stage⟩ := himpl ε₀ hε₀_pos (le_refl ε₀)
  obtain ⟨n_switch, hn_switch⟩ := hswitch (2 * η) h2η_pos h2η_le
  obtain ⟨n_asy1, hn_asy1⟩ := exists_nat_rpow_ge hη_pos 2
  obtain ⟨n_asy2, hn_asy2⟩ := exists_nat_rpow_ge hδ_gap 8
  refine ⟨ε₀, hε₀_pos, max 3 (max n_stage (max n_switch (max n_asy1 n_asy2))), ?_⟩
  intro V _ G _ k hn hmindeg hk1 hk_floor hAtMost
  classical
  have hn3 : 3 ≤ Fintype.card V := (le_max_left 3 _).trans hn
  have hn_st : n_stage ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right 3 _).trans hn)
  have hn_sw : n_switch ≤ Fintype.card V :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 3 _).trans hn))
  have hn_a1 : n_asy1 ≤ Fintype.card V :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right 3 _).trans hn)))
  have hn_a2 : n_asy2 ≤ Fintype.card V :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right 3 _).trans hn)))
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hk_real : (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - δ) :=
    (Nat.le_floor_iff (Real.rpow_nonneg hn_pos.le _)).mp hk_floor
  obtain ⟨C₀, hC₀_2f, hC₀_cnt⟩ := hAtMost
  let ℓ : ℕ := cycleCount C₀
  have hℓ1 : 1 ≤ ℓ := cycleCount_pos C₀
  rcases Nat.eq_or_lt_of_le hℓ1 with hℓ_eq1 | hℓ_gt1
  · have hC₀_ham : IsHamiltonCycle G C₀ :=
      isHamiltonCycle_iff_isTwoFactor_and_cycleCount_eq_one.mpr ⟨hC₀_2f, hℓ_eq1.symm⟩
    obtain ⟨C', hC'_ham, _, hC'_c4⟩ := hn_stage G C₀ ∅ hn_st hmindeg hC₀_ham
      (Set.empty_subset _) (by simp only [Set.ncard_empty, Nat.cast_zero]; positivity)
    have hpow_mono : (Fintype.card V : ℝ) ^ (2 - 2 * η) ≤ (Fintype.card V : ℝ) ^ (2 - η) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact hn_switch G C' 1 k hn_sw hC'_ham.isTwoFactor
      (isHamiltonCycle_iff_isTwoFactor_and_cycleCount_eq_one.mp hC'_ham).2
      (hpow_mono.trans hC'_c4) hk1 hk_real
  · obtain ⟨S⟩ := exists_spliceSetup hC₀_2f hℓ_gt1 rfl
    let G' : SimpleGraph V := G ⊔ fromEdgeSet S.E_plus
    let E₀ : Set (Sym2 V) := {e ∈ S.C.edgeSet | ∃ x ∈ S.V_E, x ∈ e}
    have hG'_mindeg : (Fintype.card V : ℝ) ^ (1 - ε₀) ≤ (G'.minDegree : ℝ) :=
      hmindeg.trans
        (by exact_mod_cast SimpleGraph.minDegree_le_minDegree (G := G) (H := G') le_sup_left)
    have hC_deg : S.C.IsRegularOfDegree 2 :=
      (isHamiltonCycleOn_iff_isRegularOfDegree.mp S.C_ham.isHamiltonCycleOn).2
    have hE₀_card : E₀.ncard ≤ 8 * (ℓ - 1) := by
      let fset : Finset (Sym2 V) :=
        S.V_E.toFinset.biUnion fun v ↦ (S.C.neighborFinset v).image fun w ↦ s(v, w)
      have hsub : E₀ ⊆ (fset : Set (Sym2 V)) := by
        intro e ⟨heC, v, hvV, hve⟩
        rw [Finset.mem_coe, Finset.mem_biUnion]
        revert heC hve
        refine Sym2.ind ?_ e
        intro a b heC hve
        have hadj : S.C.Adj a b := S.C.mem_edgeSet.mp heC
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨v, Set.mem_toFinset.mpr hvV, Finset.mem_image.mpr
            ⟨b, (S.C.mem_neighborFinset v b).mpr hadj, rfl⟩⟩
        · exact ⟨v, Set.mem_toFinset.mpr hvV, Finset.mem_image.mpr
            ⟨a, (S.C.mem_neighborFinset v a).mpr hadj.symm, Sym2.eq_swap⟩⟩
      have hVE_card : S.V_E.ncard ≤ 4 * (ℓ - 1) := by
        rw [S.V_E_eq_plus]
        calc (edgeVerts S.E_plus).ncard ≤ 2 * S.E_plus.ncard := ncard_edgeVerts_le_two_mul S.E_plus
          _ = 2 * (2 * (ℓ - 1)) := by rw [S.E_plus_ncard]
          _ = 4 * (ℓ - 1) := by ring
      calc E₀.ncard ≤ fset.card :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset])
        _ ≤ ∑ v ∈ S.V_E.toFinset, ((S.C.neighborFinset v).image fun w ↦ s(v, w)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ v ∈ S.V_E.toFinset, (S.C.neighborFinset v).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = ∑ _v ∈ S.V_E.toFinset, 2 := Finset.sum_congr rfl fun v _ ↦ by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hC_deg v]
        _ = 2 * S.V_E.toFinset.card := by simp [Nat.mul_comm]
        _ = 2 * S.V_E.ncard := by rw [← Set.ncard_coe_finset S.V_E.toFinset, Set.coe_toFinset]
        _ ≤ 8 * (ℓ - 1) := by omega
    have hpow8 : (8 : ℝ) ≤ (Fintype.card V : ℝ) ^ (δ - 2 * η) := hn_asy2 (Fintype.card V) hn_a2
    have hpow2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) ^ η := hn_asy1 (Fintype.card V) hn_a1
    have hE₀_bd : (E₀.ncard : ℝ) ≤ 8 * (Fintype.card V : ℝ) ^ (1 - δ) := by
      have h1 : (E₀.ncard : ℝ) ≤ 8 * ((ℓ : ℝ) - 1) := by
        have : (E₀.ncard : ℝ) ≤ (8 * (ℓ - 1) : ℕ) := by exact_mod_cast hE₀_card
        rwa [Nat.cast_mul, Nat.cast_sub hℓ1, Nat.cast_one] at this
      have hℓk : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hC₀_cnt
      linarith
    have hE₀_real : (E₀.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - η) := by
      have hpow8' : (8 : ℝ) ≤ (Fintype.card V : ℝ) ^ (δ - η) :=
        hpow8.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      calc (E₀.ncard : ℝ) ≤ 8 * (Fintype.card V : ℝ) ^ (1 - δ) := hE₀_bd
        _ ≤ (Fintype.card V : ℝ) ^ (δ - η) * (Fintype.card V : ℝ) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right hpow8' (Real.rpow_nonneg hn_pos.le _)
        _ = (Fintype.card V : ℝ) ^ (1 - η) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    obtain ⟨C', hC'_ham, hE₀_sub, hC'_c4⟩ :=
      hn_stage G' S.C E₀ hn_st hG'_mindeg S.C_ham (fun _ h ↦ h.1) hE₀_real
    obtain ⟨hC''_2f, hC''_cnt, hc4_bound⟩ :=
      splice_unsplice_step hC₀_2f (by omega) S hC'_ham hE₀_sub
    let C'' : SimpleGraph V := (C'.deleteEdges S.E_plus) ⊔ fromEdgeSet S.E_minus
    have hc4_real : (Fintype.card V : ℝ) ^ (2 - 2 * η) ≤
        ((implantedC4Graph G C'').edgeSet.ncard : ℝ) := by
      have hc4_cast : ((implantedC4Graph G' C').edgeSet.ncard : ℝ) ≤
          ((implantedC4Graph G C'').edgeSet.ncard : ℝ) +
            (E₀.ncard : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hc4_bound
      have hbad1 : (E₀.ncard : ℝ) * (Fintype.card V : ℝ) ≤
          8 * (Fintype.card V : ℝ) ^ (1 - δ) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right hE₀_bd hn_pos.le
      have hbad2 : 8 * (Fintype.card V : ℝ) ^ (1 - δ) * (Fintype.card V : ℝ) =
          8 * (Fintype.card V : ℝ) ^ (2 - δ) := by
        rw [mul_assoc, ← Real.rpow_add_one hn_pos.ne']; congr 2; ring
      have hbad3 : 8 * (Fintype.card V : ℝ) ^ (2 - δ) ≤ (Fintype.card V : ℝ) ^ (2 - 2 * η) := by
        calc 8 * (Fintype.card V : ℝ) ^ (2 - δ)
              ≤ (Fintype.card V : ℝ) ^ (δ - 2 * η) * (Fintype.card V : ℝ) ^ (2 - δ) :=
                mul_le_mul_of_nonneg_right hpow8 (Real.rpow_nonneg hn_pos.le _)
          _ = (Fintype.card V : ℝ) ^ (2 - 2 * η) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hsum : 2 * (Fintype.card V : ℝ) ^ (2 - 2 * η) ≤ (Fintype.card V : ℝ) ^ (2 - η) := by
        calc 2 * (Fintype.card V : ℝ) ^ (2 - 2 * η)
              ≤ (Fintype.card V : ℝ) ^ η * (Fintype.card V : ℝ) ^ (2 - 2 * η) :=
                mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg hn_pos.le _)
          _ = (Fintype.card V : ℝ) ^ (2 - η) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
      linarith
    exact hn_switch G _ (cycleCount _) k hn_sw hC''_2f rfl hc4_real (hC''_cnt.trans hC₀_cnt) hk_real

/-- Hamiltonian-graph specialization of `two_factor_exact_cycles`. -/
theorem two_factor_exact_cycles_of_isHamiltonian (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
      n₀ ≤ Fintype.card V →
      (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.minDegree : ℝ) →
      1 ≤ k →
      k ≤ Nat.floor ((Fintype.card V : ℝ) ^ (1 - δ)) →
      G.IsHamiltonian →
      HasTwoFactorWithCycles G k := by
  obtain ⟨ε, hε, n₀, hmain⟩ := two_factor_exact_cycles δ hδ0 hδ1
  refine ⟨ε, hε, max n₀ 3, ?_⟩
  intro V _ _ G _ k hn hmindeg hk1 hk_floor hHam
  have hn₀ : n₀ ≤ Fintype.card V := (le_max_left n₀ 3).trans hn
  have hn3 : 3 ≤ Fintype.card V := (le_max_right n₀ 3).trans hn
  obtain ⟨C, hC⟩ := (exists_isHamiltonCycle_iff_isHamiltonian hn3).mpr hHam
  have h2f := isHamiltonCycle_iff_isTwoFactor_and_cycleCount_eq_one.mp hC
  exact hmain G k hn₀ hmindeg hk1 hk_floor ⟨C, h2f.1, by omega⟩

end MainTheorems

/-! ### Section 4: Unconditional Joint-Hypothesis Non-Vacuity Checks -/

section NonVacuity

private lemma cycleGraph_isHamiltonCycle_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    IsHamiltonCycle (completeGraph (Fin n)) (cycleGraph n) := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [isHamiltonCycle_iff, isHamiltonCycleOn_iff_isRegularOfDegree]
  have hconn : (cycleGraph n).Connected :=
    ⟨fun u v ↦ SimpleGraph.preconnected_cycleGraph u v⟩
  refine ⟨le_top, hconn, fun i ↦ ?_⟩
  have hnb : (cycleGraph n).neighborFinset i = {i - 1, i + 1} := by
    ext w; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h'
      · exact .inr rfl
      · exact .inl (eq_sub_of_add_eq h'.symm)
    · rintro (rfl | rfl)
      · have h := (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm; rwa [sub_add_cancel] at h
      · exact TauCeti.cycleGraph_adj_add_one hn i
  have hne : i - 1 ≠ i + 1 := by
    intro heq
    have h2 : (1 : Fin n) + 1 = 0 := by
      calc (1 : Fin n) + 1 = (i + 1) - (i - 1) := by abel
        _ = (i + 1) - (i + 1) := by rw [heq]
        _ = 0 := sub_self _
    have hval := congrArg Fin.val h2
    have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one' (n := n), Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

private lemma completeGraph_fin_minDegree {n : ℕ} (hn : 1 ≤ n) :
    (completeGraph (Fin n)).minDegree = n - 1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hreg : (completeGraph (Fin n)).IsRegularOfDegree (n - 1) := fun v ↦ by
    have hnb : (completeGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by ext w; simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
  have hle : (completeGraph (Fin n)).minDegree ≤ n - 1 := by
    have h := (completeGraph (Fin n)).minDegree_le_degree ⟨0, hn⟩; rwa [hreg ⟨0, hn⟩] at h
  have hge : n - 1 ≤ (completeGraph (Fin n)).minDegree :=
    SimpleGraph.le_minDegree_of_forall_le_degree (completeGraph (Fin n)) (n - 1)
      (fun v ↦ (hreg v).ge)
  omega

private lemma exists_k_witness (δ : ℝ) (hδ1 : δ ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let k : ℕ := if δ < 1 then 2 else 1
      1 ≤ k ∧ (k : ℝ) ≤ (n : ℝ) ^ (1 - δ) ∧
      k ≤ Nat.floor ((n : ℝ) ^ (1 - δ)) ∧ (δ < 1 → 2 ≤ k) := by
  by_cases hlt : δ < 1
  · obtain ⟨N, hN⟩ := exists_nat_rpow_ge (by linarith : 0 < 1 - δ) 2
    refine ⟨max 1 N, fun n hn ↦ ?_⟩
    have hk : (if δ < 1 then 2 else 1) = 2 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hpow := hN n ((le_max_right 1 N).trans hn)
    have hfloor : 2 ≤ Nat.floor ((n : ℝ) ^ (1 - δ)) :=
      (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).mpr (by exact_mod_cast hpow)
    simp only [hk]; exact ⟨by omega, by exact_mod_cast hpow, hfloor, fun _ ↦ le_refl 2⟩
  · have heq : δ = 1 := le_antisymm hδ1 (not_lt.mp hlt)
    refine ⟨1, fun n hn ↦ ?_⟩
    have hk : (if δ < 1 then 2 else 1) = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    have hrpow : (n : ℝ) ^ (1 - δ) = 1 := by rw [heq, sub_self, Real.rpow_zero]
    simp only [hk, hrpow, Nat.cast_one, Nat.floor_one]
    exact ⟨le_refl 1, le_refl 1, le_refl 1, fun h ↦ absurd h hlt⟩

/-- Unconditional joint-hypothesis non-vacuity witness for `two_factor_exact_cycles` and
`two_factor_exact_cycles_of_isHamiltonian` on `completeGraph (Fin n)`. -/
theorem two_factor_exact_cycles_nonvacuous (δ : ℝ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (n₀ : ℕ) :
    ∃ n k : ℕ, max n₀ 6 ≤ n ∧
      n₀ ≤ Fintype.card (Fin n) ∧
      (Fintype.card (Fin n) : ℝ) ^ (1 - ε) ≤ ((completeGraph (Fin n)).minDegree : ℝ) ∧
      1 ≤ k ∧
      k ≤ Nat.floor ((Fintype.card (Fin n) : ℝ) ^ (1 - δ)) ∧
      (δ < 1 → 2 ≤ k) ∧
      (completeGraph (Fin n)).IsHamiltonian ∧
      HasTwoFactorAtMostCycles (completeGraph (Fin n)) k := by
  classical
  obtain ⟨N_k, hNk⟩ := exists_k_witness δ hδ1
  obtain ⟨N_deg, hNdeg⟩ := exists_nat_rpow_ge hε0 2
  let n : ℕ := max (max n₀ 6) (max N_k N_deg)
  have hn6 : max n₀ 6 ≤ n := le_max_left _ _
  have hn_k : N_k ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_d : N_deg ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hk1, _, hk_fl, hk_lt⟩ := hNk n hn_k
  let k : ℕ := if δ < 1 then 2 else 1
  have hpow_deg : (n : ℝ) ^ (1 - ε) ≤ ((completeGraph (Fin n)).minDegree : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ε := hNdeg n hn_d
    have hdiv : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    have hhalf : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) / 2 := by
      have hmul : (n : ℝ) ^ (1 - ε) * 2 ≤ (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn_pos.le _)
      linarith
    have hmin : ((completeGraph (Fin n)).minDegree : ℝ) = (n : ℝ) - 1 := by
      rw [completeGraph_fin_minDegree (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hn_ge6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 ≤ n)
    linarith
  have hC : IsHamiltonCycle (completeGraph (Fin n)) (cycleGraph n) :=
    cycleGraph_isHamiltonCycle_completeGraph (by omega)
  have hHam : (completeGraph (Fin n)).IsHamiltonian :=
    (exists_isHamiltonCycle_iff_isHamiltonian (by simp; omega)).mp ⟨cycleGraph n, hC⟩
  have hcnt1 : cycleCount (cycleGraph n) = 1 :=
    (isHamiltonCycle_iff_isTwoFactor_and_cycleCount_eq_one.mp hC).2
  refine ⟨n, k, hn6, by simp only [Fintype.card_fin]; omega, ?_, hk1, ?_, hk_lt, hHam,
    ⟨cycleGraph n, hC.isTwoFactor, by omega⟩⟩
  · simpa only [Fintype.card_fin] using hpow_deg
  · simpa only [Fintype.card_fin] using hk_fl

/-- Unconditional joint-hypothesis non-vacuity witness for `lm_switch` on
`completeGraph (Fin n)` and `cycleGraph n`. -/
theorem lm_switch_nonvacuous (δ : ℝ) (hδ1 : δ ≤ 1)
    (η : ℝ) (hη0 : 0 < η) (n₀ : ℕ) :
    ∃ n k : ℕ, n₀ ≤ Fintype.card (Fin n) ∧
      IsTwoFactor (completeGraph (Fin n)) (cycleGraph n) ∧
      cycleCount (cycleGraph n) = 1 ∧
      (Fintype.card (Fin n) : ℝ) ^ (2 - η) ≤
        ((implantedC4Graph (completeGraph (Fin n)) (cycleGraph n)).edgeSet.ncard : ℝ) ∧
      1 ≤ k ∧
      (k : ℝ) ≤ (Fintype.card (Fin n) : ℝ) ^ (1 - δ) ∧
      (δ < 1 → 2 ≤ k) := by
  classical
  obtain ⟨N_k, hNk⟩ := exists_k_witness δ hδ1
  obtain ⟨N_c4, hNc4⟩ := exists_nat_rpow_ge hη0 64
  let n : ℕ := max (max n₀ 16) (max N_k N_c4)
  have : NeZero n := ⟨by omega⟩
  have hn16 : 16 ≤ n := (le_max_right n₀ 16).trans (le_max_left _ _)
  have hn_k : N_k ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_c4 : N_c4 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hC : IsHamiltonCycle (completeGraph (Fin n)) (cycleGraph n) :=
    cycleGraph_isHamiltonCycle_completeGraph (by omega)
  have h2f := isHamiltonCycle_iff_isTwoFactor_and_cycleCount_eq_one.mp hC
  obtain ⟨hk1, hk_real, _, hk_lt⟩ := hNk n hn_k
  let k : ℕ := if δ < 1 then 2 else 1
  let m₀ : ℕ := n / 4
  let I : Finset (ℕ × ℕ) := (Finset.range m₀) ×ˢ (Finset.Ico (2 * m₀) (3 * m₀))
  have hI_card : I.card = m₀ * m₀ := by simp [I, Finset.card_product, Nat.card_Ico]; omega
  let mkF (a : ℕ) : Fin n := ⟨a % n, Nat.mod_lt _ (by omega)⟩
  have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one' (n := n), Nat.mod_eq_of_lt (by omega)]
  have hmk_succ : ∀ a, a + 1 < n → (mkF a + 1).1 = a + 1 := fun a ha ↦ by
    rw [Fin.val_add, h1val]; dsimp [mkF]; rw [Nat.mod_add_mod, Nat.mod_eq_of_lt ha]
  have hno_adj : ∀ a b : ℕ, a < m₀ → 2 * m₀ ≤ b → b < 3 * m₀ →
      ∀ x y : Fin n, (x.1 = a ∨ x.1 = a + 1) → (y.1 = b ∨ y.1 = b + 1) →
      x ≠ y ∧ ¬ (cycleGraph n).Adj x y := by
    intro a b ha hb1 hb2 x y hx hy
    have hgap : x.1 + 4 ≤ y.1 ∧ y.1 + 4 ≤ n + x.1 := by
      rcases hx with hxa | hxa <;> rcases hy with hyb | hyb <;> omega
    refine ⟨fun h ↦ by subst h; omega, fun hadj ↦ ?_⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h1
    · have hv := congrArg Fin.val h1; rw [Fin.val_add, h1val] at hv
      rcases Nat.lt_or_ge (x.1 + 1) n with hlt | hge <;>
        [rw [Nat.mod_eq_of_lt hlt] at hv; rw [show (x.1 + 1) % n = 0 from by
          rw [show x.1 + 1 = n by omega, Nat.mod_self]] at hv] <;> omega
    · have hv := congrArg Fin.val h1; rw [Fin.val_add, h1val] at hv
      rcases Nat.lt_or_ge (y.1 + 1) n with hlt | hge <;>
        [rw [Nat.mod_eq_of_lt hlt] at hv; rw [show (y.1 + 1) % n = 0 from by
          rw [show y.1 + 1 = n by omega, Nat.mod_self]] at hv] <;> omega
  let φ : ℕ × ℕ → Sym2 (Sym2 (Fin n)) := fun p ↦ s(s(mkF p.1, mkF p.1 + 1), s(mkF p.2, mkF p.2 + 1))
  have hφ_sub : (I.image φ : Set (Sym2 (Sym2 (Fin n)))) ⊆
      {q : Sym2 (Sym2 (Fin n)) | ∃ e₁ ∈ (cycleGraph n).edgeSet, ∃ e₂ ∈ (cycleGraph n).edgeSet,
        q = s(e₁, e₂) ∧ IsImplantedC4Pair (completeGraph (Fin n)) (cycleGraph n) e₁ e₂} := by
    intro q hq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, I, Finset.mem_product,
      Finset.mem_range, Finset.mem_Ico] at hq
    rcases hq with ⟨⟨a, b⟩, ⟨ha, hb1, hb2⟩, rfl⟩
    have ha_v : (mkF a).1 = a := Nat.mod_eq_of_lt (by omega)
    have hb_v : (mkF b).1 = b := Nat.mod_eq_of_lt (by omega)
    have ha1 := hmk_succ a (by omega); have hb1' := hmk_succ b (by omega)
    have hdisj : DisjointEdges s(mkF a, mkF a + 1) s(mkF b, mkF b + 1) := by
      rw [disjointEdges_mk_iff]
      exact ⟨(hno_adj a b ha hb1 hb2 _ _ (.inl ha_v) (.inl hb_v)).1,
        (hno_adj a b ha hb1 hb2 _ _ (.inl ha_v) (.inr hb1')).1,
        (hno_adj a b ha hb1 hb2 _ _ (.inr ha1) (.inl hb_v)).1,
        (hno_adj a b ha hb1 hb2 _ _ (.inr ha1) (.inr hb1')).1⟩
    refine ⟨_, TauCeti.cycleGraph_adj_add_one (by omega) (mkF a),
      _, TauCeti.cycleGraph_adj_add_one (by omega) (mkF b), rfl,
      TauCeti.cycleGraph_adj_add_one (by omega) (mkF a),
      TauCeti.cycleGraph_adj_add_one (by omega) (mkF b), hdisj,
      mkF a, mkF a + 1, mkF b, mkF b + 1, rfl, rfl,
      hno_adj a b ha hb1 hb2 _ _ (.inr ha1) (.inl hb_v),
      let h := hno_adj a b ha hb1 hb2 _ _ (.inl ha_v) (.inr hb1'); ⟨h.1.symm, fun hc ↦ h.2 hc.symm⟩⟩
  have hedge_eq : ∀ u v : ℕ, u + 1 < n → v + 1 < n →
      s(mkF u, mkF u + 1) = s(mkF v, mkF v + 1) → u = v := by
    intro u v hu hv h
    have hu0 : (mkF u).1 = u := Nat.mod_eq_of_lt (by omega)
    have hv0 : (mkF v).1 = v := Nat.mod_eq_of_lt (by omega)
    have hu1 := hmk_succ u hu; have hv1 := hmk_succ v hv
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left _ _ : mkF u ∈ s(mkF v, mkF v + 1)) with h1 | h1 <;>
      rcases Sym2.mem_iff.mp (h.symm ▸ Sym2.mem_mk_left _ _ : mkF v ∈ s(mkF u, mkF u +
        1)) with h2 | h2
    · exact hu0 ▸ hv0 ▸ congrArg Fin.val h1
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
  have hφ_inj : Set.InjOn φ (I : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_coe, I, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp₁ hp₂
    dsimp only [φ] at heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hl, hr⟩ | ⟨hl, _⟩
    · exact Prod.ext (hedge_eq a₁ a₂ (by omega) (by omega) hl)
        (hedge_eq b₁ b₂ (by omega) (by omega) hr)
    · exfalso
      have ha_v : (mkF a₁).1 = a₁ := Nat.mod_eq_of_lt (by omega)
      have hb_v : (mkF b₂).1 = b₂ := Nat.mod_eq_of_lt (by omega)
      have hb1 := hmk_succ b₂ (by omega)
      rcases Sym2.mem_iff.mp (hl ▸ Sym2.mem_mk_left _ _ : mkF a₁ ∈ s(mkF b₂, mkF b₂ +
        1)) with h | h <;>
        have := congrArg Fin.val h <;> omega
  have hc4_nat : m₀ * m₀ ≤
      (implantedC4Graph (completeGraph (Fin n)) (cycleGraph n)).edgeSet.ncard := by
    rw [← implantedC4InduceCount_edgeSet, implantedC4InduceCount_eq_ncard_pairs]
    calc m₀ * m₀ = I.card := hI_card.symm
      _ = (I.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
      _ = (I.image φ : Set (Sym2 (Sym2 (Fin n)))).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ _ := Set.ncard_le_ncard hφ_sub (Set.toFinite _)
  have hc4_real : (Fintype.card (Fin n) : ℝ) ^ (2 - η) ≤
      ((implantedC4Graph (completeGraph (Fin n)) (cycleGraph n)).edgeSet.ncard : ℝ) := by
    rw [Fintype.card_fin]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h64 : (64 : ℝ) ≤ (n : ℝ) ^ η := hNc4 n hn_c4
    have hm_ge : (n : ℝ) ≤ 8 * (m₀ : ℝ) := by exact_mod_cast (by omega : n ≤ 8 * m₀)
    have hsq : (n : ℝ) ^ 2 ≤ 64 * ((m₀ * m₀ : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ^ 2 ≤ (8 * (m₀ : ℝ)) ^ 2 := pow_le_pow_left₀ hn_pos.le hm_ge 2
      have h2 : (8 * (m₀ : ℝ)) ^ 2 = 64 * ((m₀ * m₀ : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hc4_cast : ((m₀ * m₀ : ℕ) : ℝ) ≤
        ((implantedC4Graph (completeGraph (Fin n)) (cycleGraph n)).edgeSet.ncard : ℝ) := by
      exact_mod_cast hc4_nat
    have hmul : (n : ℝ) ^ (2 - η) * (n : ℝ) ^ η = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_two]
    have hdiv : (n : ℝ) ^ (2 - η) * 64 ≤ (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h64 (Real.rpow_nonneg hn_pos.le (2 - η))
      linarith
    linarith
  refine ⟨n, k, by simp only [Fintype.card_fin]; omega, h2f.1, h2f.2, hc4_real, hk1, ?_, hk_lt⟩
  simpa only [Fintype.card_fin] using hk_real

end NonVacuity

end Papers.arxiv_2605_11288
