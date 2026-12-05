/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2608_24510.Approx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Optimal MLA and `(4 - 2 / (Δ - 1))`-Approximation on Hypercubes

This module gives an unconditional proof under standard Lean axioms of Harper's (1964)
edge-isoperimetric theorem and optimal Minimum Linear Arrangement on the `d`-dimensional
hypercube `SimpleGraph.hypercubeGraph d` (via Hart's 1976 inductive proof), and combines it
with `Starfy` (`thm:starfy`) to obtain an unconditional `(4 - 2 / (Δ - 1))`-approximation for
`GiC` on hypercubes (`corollary:factor-4-approx`, `main.tex:629-643`).
-/

public section

namespace Papers.arxiv_2608_24510

/-! ### Binary popcount and Hart's (1976) superadditivity inequality -/

/-- Binary Hamming weight (number of `1`-bits) of a natural number `n`. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

theorem popcount_zero : popcount 0 = 0 := by
  unfold popcount; rfl

theorem popcount_two_mul (k : ℕ) : popcount (2 * k) = popcount k := by
  cases k with
  | zero => rfl
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, popcount]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv, zero_add]

theorem popcount_two_mul_add_one (k : ℕ) : popcount (2 * k + 1) = popcount k + 1 := by
  rw [popcount]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv, add_comm]

/-- Cumulative binary weight `harperSum n = ∑_{k < n} popcount k` (the exact maximum number of
undirected internal edges induced by `n` vertices of a hypercube). -/
def harperSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, popcount k

theorem harperSum_zero : harperSum 0 = 0 := by simp [harperSum]

theorem harperSum_succ (n : ℕ) : harperSum (n + 1) = harperSum n + popcount n := by
  simp [harperSum, Finset.sum_range_succ]

theorem harperSum_two_mul (m : ℕ) : harperSum (2 * m) = 2 * harperSum m + m := by
  induction m with
  | zero => simp [harperSum]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, harperSum_succ, harperSum_succ, ih, harperSum_succ,
      popcount_two_mul, popcount_two_mul_add_one]
    omega

theorem harperSum_two_mul_add_one (m : ℕ) :
    harperSum (2 * m + 1) = harperSum m + harperSum (m + 1) + m := by
  rw [harperSum_succ, harperSum_two_mul, harperSum_succ, popcount_two_mul]
  omega

/-- **Hart (1976) inequality**: for all `b ≤ a`,
`harperSum a + harperSum b + b ≤ harperSum (a + b)`. -/
theorem harperSum_add_ge :
    ∀ a b : ℕ, b ≤ a → harperSum a + harperSum b + b ≤ harperSum (a + b) := by
  intro a b hba
  suffices ∀ n a b : ℕ, a + b = n → b ≤ a → harperSum a + harperSum b + b ≤ harperSum (a + b) by
    exact this (a + b) a b rfl hba
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hab hba
    by_cases heq : a = b
    · subst heq
      have h2 : a + a = 2 * a := by omega
      rw [h2, harperSum_two_mul]
      omega
    · have hlt : b < a := by omega
      set p := a / 2
      set q := b / 2
      rcases Nat.even_or_odd a with ⟨p', hp'⟩ | ⟨p', hp'⟩ <;>
        rcases Nat.even_or_odd b with ⟨q', hq'⟩ | ⟨q', hq'⟩
      · have ha : a = 2 * p' := by omega
        have hb : b = 2 * q' := by omega
        rw [ha, hb, show 2 * p' + 2 * q' = 2 * (p' + q') by omega,
          harperSum_two_mul, harperSum_two_mul, harperSum_two_mul]
        have h1 := ih (p' + q') (by omega) p' q' rfl (by omega)
        omega
      · have ha : a = 2 * p' := by omega
        have hb : b = 2 * q' + 1 := by omega
        rw [ha, hb, show 2 * p' + (2 * q' + 1) = 2 * (p' + q') + 1 by omega,
          harperSum_two_mul, harperSum_two_mul_add_one, harperSum_two_mul_add_one]
        have h1 := ih (p' + q') (by omega) p' q' rfl (by omega)
        have h2 := ih (p' + (q' + 1)) (by omega) p' (q' + 1) rfl (by omega)
        have h3 : p' + (q' + 1) = p' + q' + 1 := by omega
        rw [h3] at h2
        omega
      · have ha : a = 2 * p' + 1 := by omega
        have hb : b = 2 * q' := by omega
        by_cases hpq : p' + q' = 0
        · have : p' = 0 := by omega
          have : q' = 0 := by omega
          subst this
          have : p' = 0 := by omega
          subst this
          simp [ha, hb, harperSum]
        · rw [ha, hb, show (2 * p' + 1) + 2 * q' = 2 * (p' + q') + 1 by omega,
            harperSum_two_mul_add_one, harperSum_two_mul, harperSum_two_mul_add_one]
          have h1 := ih (p' + q') (by omega) p' q' rfl (by omega)
          have h2 := ih ((p' + 1) + q') (by omega) (p' + 1) q' rfl (by omega)
          have h3 : p' + 1 + q' = p' + q' + 1 := by omega
          rw [h3] at h2
          omega
      · have ha : a = 2 * p' + 1 := by omega
        have hb : b = 2 * q' + 1 := by omega
        rw [ha, hb, show (2 * p' + 1) + (2 * q' + 1) = 2 * (p' + q' + 1) by omega,
          harperSum_two_mul_add_one, harperSum_two_mul_add_one, harperSum_two_mul]
        have h1 := ih ((p' + 1) + q') (by omega) (p' + 1) q' rfl (by omega)
        have h2 := ih (p' + (q' + 1)) (by omega) p' (q' + 1) rfl (by omega)
        have h3 : p' + 1 + q' = p' + q' + 1 := by omega
        have h4 : p' + (q' + 1) = p' + q' + 1 := by omega
        rw [h3] at h1
        rw [h4] at h2
        omega

theorem harperSum_add_min_le (a b : ℕ) :
    harperSum a + harperSum b + min a b ≤ harperSum (a + b) := by
  rcases le_total b a with hba | hab
  · rw [min_eq_right hba]; exact harperSum_add_ge a b hba
  · rw [min_eq_left hab, add_comm a b, add_comm (harperSum a) (harperSum b)]
    exact harperSum_add_ge b a hab

/-! ### Harper's edge-isoperimetric theorem on `SimpleGraph.hypercubeGraph d` -/

/-- Twice the number of internal edges of `G` induced by vertex subset `S`. -/
def dirInternalEdges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0

/-- Number of edges of `G` crossing between `S` and `Sᶜ`. -/
noncomputable def cutSize {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ := by
  classical
  exact ∑ u ∈ S, ∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0

theorem cutSize_add_dirInternalEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    cutSize G S + dirInternalEdges G S = ∑ u ∈ S, G.degree u := by
  classical
  unfold cutSize dirInternalEdges
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [add_comm, Finset.sum_add_sum_compl, ← SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1; ext v; simp

/-- **Harper's (1964) edge-isoperimetric theorem**: any `k`-vertex subset `S` of the
`d`-dimensional hypercube `Q_d` induces at most `harperSum k` edges
(`dirInternalEdges (hypercubeGraph d) S ≤ 2 * harperSum S.card`). -/
theorem harper_edge_isoperimetric :
    ∀ (d : ℕ) (S : Finset (Fin d → Bool)),
      dirInternalEdges (SimpleGraph.hypercubeGraph d) S ≤ 2 * harperSum S.card := by
  intro d
  induction d with
  | zero =>
    intro S
    unfold dirInternalEdges
    have h0 : ∀ u v : Fin 0 → Bool, ¬(SimpleGraph.hypercubeGraph 0).Adj u v := by
      intro u v h
      obtain ⟨i, -, -⟩ := (SimpleGraph.hypercubeGraph_adj).mp h
      exact Fin.elim0 i
    have hsum : (∑ u ∈ S, ∑ v ∈ S, if (SimpleGraph.hypercubeGraph 0).Adj u v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by simp only [h0, ↓reduceIte]
    omega
  | succ d ih =>
    intro S
    classical
    let A : Finset (Fin (d + 1) → Bool) := S.filter fun x ↦ x (Fin.last d) = false
    let B : Finset (Fin (d + 1) → Bool) := S.filter fun x ↦ x (Fin.last d) = true
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h1 := (Finset.mem_filter.mp hxA).2
      have h2 := (Finset.mem_filter.mp hxB).2
      rw [h1] at h2; cases h2
    have hunion : A ∪ B = S := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, A, B]
      cases hx : x (Fin.last d) <;> simp
    have hcard : A.card + B.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    let S₀ : Finset (Fin d → Bool) := A.image Fin.init
    let S₁ : Finset (Fin d → Bool) := B.image Fin.init
    have hinit_injA : Set.InjOn Fin.init (A : Set (Fin (d + 1) → Bool)) := by
      intro x hx y hy hxy
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
      · exact congrFun hxy j
    have hinit_injB : Set.InjOn Fin.init (B : Set (Fin (d + 1) → Bool)) := by
      intro x hx y hy hxy
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
      · exact congrFun hxy j
    have hcard0 : S₀.card = A.card := Finset.card_image_of_injOn hinit_injA
    have hcard1 : S₁.card = B.card := Finset.card_image_of_injOn hinit_injB
    have hadj_same : ∀ x y : Fin (d + 1) → Bool, x (Fin.last d) = y (Fin.last d) →
        ((SimpleGraph.hypercubeGraph (d + 1)).Adj x y ↔
          (SimpleGraph.hypercubeGraph d).Adj (Fin.init x) (Fin.init y)) := by
      intro x y hlast
      simp only [SimpleGraph.hypercubeGraph_adj, Fin.init]
      constructor
      · rintro ⟨i, hne, hrest⟩
        refine Fin.lastCases (fun h ↦ absurd hlast h) (fun j hne' hrest' ↦ ?_) i hne hrest
        exact ⟨j, hne', fun k hk ↦ hrest' k.castSucc (by simpa [Fin.ext_iff] using hk)⟩
      · rintro ⟨j, hne, hrest⟩
        refine ⟨j.castSucc, hne, fun k hk ↦ ?_⟩
        revert hk
        refine Fin.lastCases (fun _ ↦ hlast) (fun m hm ↦ ?_) k
        exact hrest m (fun h ↦ hm (by simp [h]))
    have hadj_diff : ∀ x y : Fin (d + 1) → Bool, x (Fin.last d) ≠ y (Fin.last d) →
        ((SimpleGraph.hypercubeGraph (d + 1)).Adj x y ↔ Fin.init x = Fin.init y) := by
      intro x y hlast
      simp only [SimpleGraph.hypercubeGraph_adj]
      constructor
      · rintro ⟨i, -, hrest⟩
        funext j
        have hjne : j.castSucc ≠ i := by
          intro h
          have hi : i = Fin.last d := by
            by_contra hne
            exact hlast (hrest (Fin.last d) (Ne.symm hne))
          rw [hi] at h
          exact Fin.castSucc_ne_last j h
        exact hrest j.castSucc hjne
      · intro hinit
        refine ⟨Fin.last d, hlast, fun k hk ↦ ?_⟩
        refine Fin.lastCases (fun h ↦ absurd rfl h) (fun m _ ↦ congrFun hinit m) k hk
    -- Split `dirInternalEdges` into 4 blocks: `A×A`, `A×B`, `B×A`, `B×B`.
    have hsplit : dirInternalEdges (SimpleGraph.hypercubeGraph (d + 1)) S =
        (∑ u ∈ A, ∑ v ∈ A, if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0) +
        (∑ u ∈ B, ∑ v ∈ B, if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0) +
        (∑ u ∈ A, ∑ v ∈ B, if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0) +
        (∑ u ∈ B, ∑ v ∈ A, if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0) := by
      unfold dirInternalEdges
      rw [← hunion, Finset.sum_union hdisj]
      simp_rw [Finset.sum_union hdisj]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      omega
    have hAA : (∑ u ∈ A, ∑ v ∈ A,
        if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0) =
        dirInternalEdges (SimpleGraph.hypercubeGraph d) S₀ := by
      unfold dirInternalEdges
      rw [show S₀ = A.image Fin.init from rfl, Finset.sum_image hinit_injA]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.sum_image hinit_injA]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hEq := hadj_same u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      simp only [hEq]
    have hBB : (∑ u ∈ B, ∑ v ∈ B,
        if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0) =
        dirInternalEdges (SimpleGraph.hypercubeGraph d) S₁ := by
      unfold dirInternalEdges
      rw [show S₁ = B.image Fin.init from rfl, Finset.sum_image hinit_injB]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.sum_image hinit_injB]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hEq := hadj_same u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      simp only [hEq]
    have hAB : (∑ u ∈ A, ∑ v ∈ B,
        if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0) = (S₀ ∩ S₁).card := by
      rw [show S₀ = A.image Fin.init from rfl, show S₁ = B.image Fin.init from rfl]
      calc ∑ u ∈ A, ∑ v ∈ B, (if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0)
          = ∑ u ∈ A, ∑ v ∈ B, (if Fin.init u = Fin.init v then 1 else 0) := by
            refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
            have hne : u (Fin.last d) ≠ v (Fin.last d) := by
              rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]; decide
            simp only [hadj_diff u v hne]
        _ = ∑ x ∈ A.image Fin.init, ∑ y ∈ B.image Fin.init, (if x = y then 1 else 0) := by
            rw [Finset.sum_image hinit_injA]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_image hinit_injB]
        _ = ∑ x ∈ A.image Fin.init, (if x ∈ B.image Fin.init then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ∈ B.image Fin.init
            · rw [Finset.sum_eq_single x]
              · simp [hx]
              · intro y _ hyx; simp [Ne.symm hyx]
              · intro h'; exact absurd hx h'
            · simp only [hx, ↓reduceIte]
              exact Finset.sum_eq_zero fun y hy ↦ by
                have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
                simp [hne]
        _ = (A.image Fin.init ∩ B.image Fin.init).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.filter_mem_eq_inter]
    have hBA : (∑ u ∈ B, ∑ v ∈ A,
        if (SimpleGraph.hypercubeGraph (d + 1)).Adj u v then 1 else 0) = (S₀ ∩ S₁).card := by
      rw [Finset.sum_comm, ← hAB]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : (SimpleGraph.hypercubeGraph (d + 1)).Adj v u
      · simp only [h, h.symm, ↓reduceIte]
      · have h' : ¬(SimpleGraph.hypercubeGraph (d + 1)).Adj u v := fun h' ↦ h h'.symm
        simp only [h, h', ↓reduceIte]
    have hinter_le : (S₀ ∩ S₁).card ≤ min S₀.card S₁.card :=
      le_min (Finset.card_le_card Finset.inter_subset_left)
        (Finset.card_le_card Finset.inter_subset_right)
    have h0 := ih S₀
    have h1 := ih S₁
    have hhart := harperSum_add_min_le S₀.card S₁.card
    rw [hsplit, hAA, hBB, hAB, hBA]
    rw [hcard0, hcard1, hcard] at hhart
    rw [hcard0] at h0
    rw [hcard1] at h1
    rw [hcard0, hcard1] at hinter_le
    omega

/-! ### Cut-sum identity for `mlaCost` and optimality of the binary ordering -/

/-- For any graph `G` and linear arrangement `π`, `mlaCost G π` equals the sum of all prefix cut
sizes `∑_{t = 1}^{|V|-1} cutSize G {v | π v < t}`. -/
theorem mlaCost_eq_sum_prefix_cuts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : LinearArrangement V) :
    mlaCost G π = ∑ t ∈ Finset.Ico 1 (Fintype.card V),
      cutSize G (Finset.univ.filter fun v ↦ (π v).val < t) := by
  classical
  have h2 : 2 * mlaCost G π =
      2 * ∑ t ∈ Finset.Ico 1 (Fintype.card V),
        cutSize G (Finset.univ.filter fun v ↦ (π v).val < t) := by
    rw [mlaCost_eq_graphCost_pathOfArrangement, two_mul_graphCost]
    have hcut_eq : ∀ t : ℕ,
        2 * cutSize G (Finset.univ.filter fun v ↦ (π v).val < t) =
        ∑ u : V, ∑ v : V,
          if G.Adj u v then
            (if ((π u).val < t ∧ t ≤ (π v).val) ∨ ((π v).val < t ∧ t ≤ (π u).val) then 1 else 0)
          else 0 := by
      intro t
      set S := Finset.univ.filter fun v : V ↦ (π v).val < t
      have h1 : cutSize G S =
          ∑ u : V, ∑ v : V, if G.Adj u v then (if (π u).val < t ∧ t ≤ (π v).val then 1 else 0)
            else 0 := by
        unfold cutSize
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hSc : Sᶜ = Finset.univ.filter fun v : V ↦ t ≤ (π v).val := by
          ext v; simp [S]
        rw [hSc, Finset.sum_filter]
        by_cases hu : (π u).val < t
        · simp only [hu, ↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
        · simp only [hu, ↓reduceIte, false_and]
          symm
          exact Finset.sum_eq_zero fun v _ ↦ by simp
      have h2' : cutSize G S =
          ∑ u : V, ∑ v : V, if G.Adj u v then (if (π v).val < t ∧ t ≤ (π u).val then 1 else 0)
            else 0 := by
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : G.Adj v u
        · simp only [h, h.symm, ↓reduceIte]
        · have h' : ¬G.Adj u v := fun h' ↦ h h'.symm
          simp only [h, h', ↓reduceIte]
      have hadd : 2 * cutSize G S = cutSize G S + cutSize G S := by omega
      rw [hadd]
      conv_lhs => rw [h1]; arg 2; rw [← h1, h2']
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte]
        by_cases h1' : (π u).val < t ∧ t ≤ (π v).val
        · have h2'' : ¬((π v).val < t ∧ t ≤ (π u).val) := by omega
          simp [h1', h2'']
        · by_cases h2'' : (π v).val < t ∧ t ≤ (π u).val <;> simp [h1', h2'']
      · simp [huv]
    rw [Finset.mul_sum]
    simp_rw [hcut_eq]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte, dist_pathOfArrangement]
      have hcount : ∀ a b : ℕ, a < Fintype.card V → b < Fintype.card V →
          Int.natAbs ((a : ℤ) - (b : ℤ)) =
          ∑ t ∈ Finset.Ico 1 (Fintype.card V),
            if (a < t ∧ t ≤ b) ∨ (b < t ∧ t ≤ a) then 1 else 0 := by
        intro a b ha hb
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        rcases le_total a b with hab | hba
        · have hfilt : (Finset.Ico 1 (Fintype.card V)).filter
              (fun t ↦ (a < t ∧ t ≤ b) ∨ (b < t ∧ t ≤ a)) = Finset.Ico (a + 1) (b + 1) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          rw [hfilt, Nat.card_Ico]; omega
        · have hfilt : (Finset.Ico 1 (Fintype.card V)).filter
              (fun t ↦ (a < t ∧ t ≤ b) ∨ (b < t ∧ t ≤ a)) = Finset.Ico (b + 1) (a + 1) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
          rw [hfilt, Nat.card_Ico]; omega
      exact hcount (π u).val (π v).val (π u).isLt (π v).isLt
    · simp [huv]
  omega

/-- Little-endian binary value of a bit-vector `x : Fin d → Bool`. -/
def boolVecToNat {d : ℕ} (x : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if x i then 2 ^ i.val else 0

/-- Bit-vector representation of `k < 2 ^ d` (inverse to `boolVecToNat`). -/
def natToBoolVec (d k : ℕ) : Fin d → Bool :=
  fun i ↦ k.testBit i.val

theorem boolVecToNat_lt {d : ℕ} (x : Fin d → Bool) : boolVecToNat x < 2 ^ d := by
  induction d with
  | zero => simp [boolVecToNat]
  | succ d ih =>
    unfold boolVecToNat
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin d, (if x i.castSucc then 2 ^ i.castSucc.val else 0) =
        boolVecToNat (Fin.init x) := rfl
    rw [hinit]
    have hlt := ih (Fin.init x)
    have hlast : (if x (Fin.last d) then 2 ^ (Fin.last d).val else 0) ≤ 2 ^ d := by
      split_ifs <;> simp
    rw [pow_succ']
    omega

theorem boolVecToNat_testBit {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (boolVecToNat x).testBit i.val = x i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have hdecomp : boolVecToNat x =
        boolVecToNat (Fin.init x) + (if x (Fin.last d) then 2 ^ d else 0) := by
      unfold boolVecToNat
      rw [Fin.sum_univ_castSucc]
      rfl
    have hlt := boolVecToNat_lt (Fin.init x)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hdecomp]
      cases hx : x (Fin.last d)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (boolVecToNat (Fin.init x) + 2 ^ d) / 2 ^ d = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
        simp [hdiv]
    · rw [hdecomp, Fin.val_castSucc]
      cases hx : x (Fin.last d)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih (Fin.init x) j
      · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ d = 2 ^ j.val * 2 ^ (d - j.val) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hdiv : (boolVecToNat (Fin.init x) + 2 ^ d) / 2 ^ j.val =
            boolVecToNat (Fin.init x) / 2 ^ j.val + 2 ^ (d - j.val) := by
          rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
        have heven : 2 ∣ 2 ^ (d - j.val) := by
          have : 1 ≤ d - j.val := by omega
          exact dvd_pow_self 2 (by omega)
        have hmod : (boolVecToNat (Fin.init x) / 2 ^ j.val + 2 ^ (d - j.val)) % 2 =
            (boolVecToNat (Fin.init x) / 2 ^ j.val) % 2 := by
          rcases heven with ⟨c, hc⟩
          rw [hc]; omega
        rw [hdiv, hmod]
        have hih := ih (Fin.init x) j
        simpa [Nat.testBit_eq_decide_div_mod_eq, Fin.init] using hih

theorem boolVecToNat_natToBoolVec {d k : ℕ} (hk : k < 2 ^ d) :
    boolVecToNat (natToBoolVec d k) = k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · have h := boolVecToNat_testBit (natToBoolVec d k) ⟨i, hi⟩
    simpa [natToBoolVec] using h
  · have hlt1 : boolVecToNat (natToBoolVec d k) < 2 ^ i :=
      lt_of_lt_of_le (boolVecToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : k < 2 ^ i :=
      lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem card_boolVec_eq_popcount {d : ℕ} (x : Fin d → Bool) :
    (Finset.univ.filter fun i : Fin d ↦ x i = true).card = popcount (boolVecToNat x) := by
  induction d with
  | zero => simp [boolVecToNat, popcount]
  | succ d ih =>
    let tail : Fin d → Bool := fun j ↦ x j.succ
    have hval : boolVecToNat x = (if x 0 then 1 else 0) + 2 * boolVecToNat tail := by
      unfold boolVecToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', tail]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have hcard : (Finset.univ.filter fun i : Fin (d + 1) ↦ x i = true).card =
        (if x 0 then 1 else 0) + (Finset.univ.filter fun j : Fin d ↦ tail j = true).card := by
      have hsum : ∀ (n : ℕ) (f : Fin n → Bool),
          (Finset.univ.filter fun i : Fin n ↦ f i = true).card =
          ∑ i : Fin n, if f i then 1 else 0 := fun n f ↦ by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      rw [hsum, hsum, Fin.sum_univ_succ]
    rw [hcard, ih tail, hval]
    cases x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, popcount_two_mul]
    · simp only [↓reduceIte]
      rw [add_comm 1 (2 * boolVecToNat tail), popcount_two_mul_add_one, add_comm]

/-- The standard binary (lexicographic) linear arrangement of the `d`-dimensional hypercube. -/
def hypercubeBinaryArrangement (d : ℕ) : LinearArrangement (Fin d → Bool) :=
  let hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  let e : (Fin d → Bool) ≃ Fin (2 ^ d) :=
    { toFun := fun x ↦ ⟨boolVecToNat x, boolVecToNat_lt x⟩
      invFun := fun k ↦ natToBoolVec d k.val
      left_inv := fun x ↦ by
        funext i
        simpa [natToBoolVec] using boolVecToNat_testBit x i
      right_inv := fun k ↦ Fin.ext (boolVecToNat_natToBoolVec k.isLt) }
  e.trans (finCongr hcard.symm)

theorem hypercubeBinaryArrangement_val {d : ℕ} (x : Fin d → Bool) :
    (hypercubeBinaryArrangement d x).val = boolVecToNat x := by
  simp [hypercubeBinaryArrangement]

/-- **Harper's (1964) optimality theorem**: the binary linear arrangement
`hypercubeBinaryArrangement d` is an exact optimal Minimum Linear Arrangement of the
`d`-dimensional hypercube `SimpleGraph.hypercubeGraph d`. -/
theorem isOptimalMLA_hypercubeGraph_binary (d : ℕ) :
    IsOptimalMLA (SimpleGraph.hypercubeGraph d) (hypercubeBinaryArrangement d) := by
  classical
  rw [isOptimalMLA_iff]
  intro π
  rw [mlaCost_eq_sum_prefix_cuts, mlaCost_eq_sum_prefix_cuts]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht_lt : t < 2 ^ d := by
    rw [Finset.mem_Ico] at ht
    have hc : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
    omega
  set S_bin := Finset.univ.filter fun v : Fin d → Bool ↦ (hypercubeBinaryArrangement d v).val < t
  set S_π := Finset.univ.filter fun v : Fin d → Bool ↦ (π v).val < t
  have hcard_eq : ∀ (σ : LinearArrangement (Fin d → Bool)),
      (Finset.univ.filter fun v : Fin d → Bool ↦ (σ v).val < t).card = t := by
    intro σ
    have hlt : t ≤ Fintype.card (Fin d → Bool) := by
      rw [Finset.mem_Ico] at ht; omega
    calc (Finset.univ.filter fun v : Fin d → Bool ↦ (σ v).val < t).card
        = (Finset.univ.filter fun k : Fin (Fintype.card (Fin d → Bool)) ↦ k.val < t).card := by
          refine Finset.card_bij (fun v _ ↦ σ v) ?_ ?_ ?_
          · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
          · intro u _ v _ h; exact σ.injective h
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨σ.symm k, by simp [hk], by simp⟩
      _ = (Finset.range t).card := by
          refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_range.mpr hk
          · intro k₁ _ k₂ _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
      _ = t := Finset.card_range t
  have hcard_bin : S_bin.card = t := hcard_eq (hypercubeBinaryArrangement d)
  have hcard_π : S_π.card = t := hcard_eq π
  have hdeg_bin : ∑ u ∈ S_bin, (SimpleGraph.hypercubeGraph d).degree u = d * t := by
    simp only [SimpleGraph.degree_hypercubeGraph, Finset.sum_const, smul_eq_mul, hcard_bin,
      mul_comm]
  have hdeg_π : ∑ u ∈ S_π, (SimpleGraph.hypercubeGraph d).degree u = d * t := by
    simp only [SimpleGraph.degree_hypercubeGraph, Finset.sum_const, smul_eq_mul, hcard_π, mul_comm]
  have hbal_bin := cutSize_add_dirInternalEdges (SimpleGraph.hypercubeGraph d) S_bin
  have hbal_π := cutSize_add_dirInternalEdges (SimpleGraph.hypercubeGraph d) S_π
  rw [hdeg_bin] at hbal_bin
  rw [hdeg_π] at hbal_π
  have hharper_π : dirInternalEdges (SimpleGraph.hypercubeGraph d) S_π ≤ 2 * harperSum t := by
    rw [← hcard_π]; exact harper_edge_isoperimetric d S_π
  have hbin_exact : dirInternalEdges (SimpleGraph.hypercubeGraph d) S_bin = 2 * harperSum t := by
    have hlower : 2 * harperSum t ≤ dirInternalEdges (SimpleGraph.hypercubeGraph d) S_bin := by
      have hsplit : dirInternalEdges (SimpleGraph.hypercubeGraph d) S_bin =
          (∑ u ∈ S_bin, ∑ v ∈ S_bin,
            if (SimpleGraph.hypercubeGraph d).Adj u v ∧ boolVecToNat v < boolVecToNat u then 1
            else 0) +
          (∑ u ∈ S_bin, ∑ v ∈ S_bin,
            if (SimpleGraph.hypercubeGraph d).Adj u v ∧ boolVecToNat u < boolVecToNat v then 1
            else 0) := by
        unfold dirInternalEdges
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : (SimpleGraph.hypercubeGraph d).Adj u v
        · have hne : u ≠ v := (SimpleGraph.hypercubeGraph d).ne_of_adj huv
          have hval_ne : boolVecToNat u ≠ boolVecToNat v := fun h ↦ hne (by
            have hEq : hypercubeBinaryArrangement d u = hypercubeBinaryArrangement d v :=
              Fin.ext (by simp only [hypercubeBinaryArrangement_val]; exact h)
            exact (hypercubeBinaryArrangement d).injective hEq)
          rcases lt_or_gt_of_ne hval_ne with h1 | h2
          · simp only [huv, true_and, h1, not_lt.mpr (le_of_lt h1), ↓reduceIte, zero_add]
          · simp only [huv, true_and, h2, not_lt.mpr (le_of_lt h2), ↓reduceIte, add_zero]
        · simp only [huv, false_and, ↓reduceIte, add_zero]
      have hsymm :
          (∑ u ∈ S_bin, ∑ v ∈ S_bin,
            if (SimpleGraph.hypercubeGraph d).Adj u v ∧ boolVecToNat u < boolVecToNat v then 1
            else 0) =
          (∑ u ∈ S_bin, ∑ v ∈ S_bin,
            if (SimpleGraph.hypercubeGraph d).Adj u v ∧ boolVecToNat v < boolVecToNat u then 1
            else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : (SimpleGraph.hypercubeGraph d).Adj v u
        · simp only [h, h.symm, true_and]
        · have h' : ¬(SimpleGraph.hypercubeGraph d).Adj u v := fun h' ↦ h h'.symm
          simp only [h, h', false_and, ↓reduceIte]
      have hdown : ∀ u ∈ S_bin,
          (∑ v ∈ S_bin, if (SimpleGraph.hypercubeGraph d).Adj u v ∧
              boolVecToNat v < boolVecToNat u then 1 else 0) = popcount (boolVecToNat u) := by
        intro u hu
        have hu_lt : boolVecToNat u < t := by
          simpa [S_bin, hypercubeBinaryArrangement_val] using (Finset.mem_filter.mp hu).2
        have hupd_val : ∀ (w : Fin d → Bool) (i : Fin d), w i = true →
            boolVecToNat (Function.update w i false) + 2 ^ i.val = boolVecToNat w := by
          intro w i hwi
          unfold boolVecToNat
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hsum_eq :
              ∑ j ∈ Finset.univ.erase i, (if Function.update w i false j then 2 ^ j.val else 0) =
              ∑ j ∈ Finset.univ.erase i, (if w j then 2 ^ j.val else 0) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hsum_eq, Function.update_self, hwi]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          omega
        rw [← card_boolVec_eq_popcount u, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
          mul_one]
        refine (Finset.card_bij (fun i _ ↦ Function.update u i false) ?_ ?_ ?_).symm
        · intro i hi
          have hui : u i = true := (Finset.mem_filter.mp hi).2
          have hval := hupd_val u i hui
          have hpow_pos : 0 < 2 ^ i.val := by positivity
          have hv_lt : boolVecToNat (Function.update u i false) < boolVecToNat u := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, hv_lt⟩
          · rw [hypercubeBinaryArrangement_val]; omega
          · rw [SimpleGraph.hypercubeGraph_adj]
            exact ⟨i, by simp [hui], fun j hj ↦ (Function.update_of_ne hj false u).symm⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          have hu1 : u i₁ = true := (Finset.mem_filter.mp hi₁).2
          by_contra hne
          have h1 := congrFun heq i₁
          rw [Function.update_self, Function.update_of_ne hne, hu1] at h1
          cases h1
        · intro v hv
          obtain ⟨-, hadj, hvlt⟩ := Finset.mem_filter.mp hv
          obtain ⟨i, hne, hrest⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
          have hui : u i = true := by
            cases hui' : u i
            · have hvi : v i = true := by
                cases hvi' : v i
                · exact absurd (hui'.trans hvi'.symm) hne
                · rfl
              have hveq : u = Function.update v i false := by
                funext j
                by_cases hji : j = i
                · subst hji; simp [hui']
                · rw [Function.update_of_ne hji]; exact hrest j hji
              have hval := hupd_val v i hvi
              rw [← hveq] at hval
              have hpow_pos : 0 < 2 ^ i.val := by positivity
              omega
            · rfl
          have hvi : v i = false := by
            cases hvi' : v i
            · rfl
            · exact absurd (hui.trans hvi'.symm) hne
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩, ?_⟩
          funext j
          by_cases hji : j = i
          · subst hji; simp [hvi]
          · rw [Function.update_of_ne hji]; exact hrest j hji
      rw [hsplit, hsymm, ← two_mul]
      have hsum_pop : ∑ u ∈ S_bin, popcount (boolVecToNat u) = harperSum t := by
        unfold harperSum
        refine Finset.sum_bij (fun u _ ↦ boolVecToNat u) ?_ ?_ ?_ ?_
        · intro u hu
          exact Finset.mem_range.mpr (by
            simpa [S_bin, hypercubeBinaryArrangement_val] using (Finset.mem_filter.mp hu).2)
        · intro u₁ _ u₂ _ h
          exact (hypercubeBinaryArrangement d).injective
            (Fin.ext (by simp [hypercubeBinaryArrangement_val, h]))
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨natToBoolVec d k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            boolVecToNat_natToBoolVec (by omega)⟩
          rw [hypercubeBinaryArrangement_val, boolVecToNat_natToBoolVec (by omega)]
          exact hk
        · intro _ _; rfl
      rw [Finset.sum_congr rfl hdown, hsum_pop]
    have hupper : dirInternalEdges (SimpleGraph.hypercubeGraph d) S_bin ≤ 2 * harperSum t := by
      rw [← hcard_bin]; exact harper_edge_isoperimetric d S_bin
    omega
  omega

/-- **Unconditional `(4 - 2 / (Δ - 1))`-approximation on hypercubes**
(`corollary:factor-4-approx`, `main.tex:629-643`): applying `Starfy` to the binary linear
arrangement yields a degree-`Δ` caterpillar on `Q_d` within factor `4 - 2 / (Δ - 1)` of optimal,
unconditionally under standard Lean axioms. -/
theorem starfy_hypercube_factor_4_approx (d : ℕ) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {Hstar : SimpleGraph (Fin d → Bool)}
    (hHstar : IsOptimalFor (degreeCaterpillars (Fin d → Bool) Δ)
      (SimpleGraph.hypercubeGraph d) Hstar) :
    (graphCost (SimpleGraph.hypercubeGraph d)
      (starfyGraph (SimpleGraph.hypercubeGraph d) hΔ (hypercubeBinaryArrangement d)) : ℝ) ≤
      (4 - 2 / ((Δ : ℝ) - 1)) * (graphCost (SimpleGraph.hypercubeGraph d) Hstar : ℝ) := by
  have hopt := isOptimalMLA_hypercubeGraph_binary d
  have happrox1 : IsApproxMLA 1 (SimpleGraph.hypercubeGraph d) (hypercubeBinaryArrangement d) := by
    rw [isApproxMLA_iff]
    intro π'
    simp only [one_mul]
    exact_mod_cast (isOptimalMLA_iff.mp hopt) π'
  have hmul := starfy_approx_multiplicative (SimpleGraph.hypercubeGraph d) hΔ zero_le_one
    happrox1 hHstar
  have heq : (1 : ℝ) + 3 - 2 / ((Δ : ℝ) - 1) = 4 - 2 / ((Δ : ℝ) - 1) := by ring
  rwa [heq] at hmul

end Papers.arxiv_2608_24510
