module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.CompleteGraphStructure

import PaperLib.Combinatorics.EdgeColoring.Factorization

/-!
# Two-Star Complete-Graph Construction (`c-two-stars`) for `arXiv:2610.21036`

Formalizes Proposition `c-two-stars` (`\label{c-two-stars}`, Section 3.2) of Jiangxu Kong,
"Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), under standard Lean
axioms: for every `n ≥ 8` divisible by `4`, `K_n` admits a rich-neighbor `(2 * n - 3)`-edge
coloring realizing two disjoint spanning rich stars, proving `rn(K_n) = 2 * n - 3` and
`s(n) ≤ 2`.
-/

public section

namespace Papers.arxiv_2610_21036

open SimpleGraph (completeGraph)

section TwoStars

private def twoStarsRaw {m : ℕ}
    (ψ : (completeGraph (Option (Fin m))).EdgeLabeling (Fin m))
    (x y : Option (Fin m) ⊕ Option (Fin m)) (hxy : x ≠ y) :
    (Fin m ⊕ Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Unit) :=
  match x, y with
  | .inl none, .inl none | .inr none, .inr none => (hxy rfl).elim
  | .inl none, .inl (some i) | .inl (some i), .inl none => Sum.inr (Sum.inl i)
  | .inr none, .inr (some j) | .inr (some j), .inr none => Sum.inr (Sum.inl j)
  | .inl none, .inr none | .inr none, .inl none => Sum.inr (Sum.inr ())
  | .inl none, .inr (some j) | .inr (some j), .inl none =>
    Sum.inl (Sum.inl (ψ.get none (some j) (fun h ↦ by cases h)))
  | .inr (some i), .inr (some j) =>
    Sum.inl (Sum.inl (ψ.get (some i) (some j) fun h ↦ hxy (by cases h; rfl)))
  | .inr none, .inl (some i) | .inl (some i), .inr none =>
    Sum.inl (Sum.inr (Sum.inl (ψ.get none (some i) (fun h ↦ by cases h))))
  | .inl (some i), .inl (some j) =>
    Sum.inl (Sum.inr (Sum.inl (ψ.get (some i) (some j) fun h ↦ hxy (by cases h; rfl))))
  | .inl (some i), .inr (some j) | .inr (some j), .inl (some i) =>
    Sum.inl (Sum.inr (Sum.inr (i + j)))

private lemma twoStarsRaw_symm {m : ℕ}
    (ψ : (completeGraph (Option (Fin m))).EdgeLabeling (Fin m))
    (x y : Option (Fin m) ⊕ Option (Fin m)) (hxy : x ≠ y) :
    twoStarsRaw ψ y x hxy.symm = twoStarsRaw ψ x y hxy := by
  rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
    simp only [twoStarsRaw]
  all_goals rw [SimpleGraph.EdgeLabeling.get_comm]

private def twoStarsSwapC (m : ℕ) :
    ((Fin m ⊕ Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Unit)) ≃
      ((Fin m ⊕ Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Unit)) where
  toFun
    | .inl (.inl a) => .inl (.inr (.inl a))
    | .inl (.inr (.inl a)) => .inl (.inl a)
    | .inl (.inr (.inr a)) => .inl (.inr (.inr a))
    | .inr a => .inr a
  invFun
    | .inl (.inl a) => .inl (.inr (.inl a))
    | .inl (.inr (.inl a)) => .inl (.inl a)
    | .inl (.inr (.inr a)) => .inl (.inr (.inr a))
    | .inr a => .inr a
  left_inv c := by rcases c with (a | (a | a)) | a <;> rfl
  right_inv c := by rcases c with (a | (a | a)) | a <;> rfl

private lemma isRichEdge_of_disjoint_colors {V C : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling C} (hφ : G.IsProperEdgeColoring φ) {u v : V} (huv : G.Adj u v)
    (hdisj : ∀ (x y : V) (hux : G.Adj u x) (hvy : G.Adj v y),
      x ≠ v → y ≠ u → φ.get u x hux ≠ φ.get v y hvy) :
    G.IsRichEdge φ ⟨s(u, v), huv⟩ := by
  rw [SimpleGraph.isRichEdge_iff_incidentColorSet_inter hφ
    (rfl : (⟨s(u, v), huv⟩ : G.edgeSet).1 = s(u, v))]
  ext γ
  simp only [Set.mem_inter_iff, SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hux, hx⟩, ⟨y, hvy, hy⟩⟩
    by_cases hxv : x = v
    · subst hxv; rw [← hx]; rfl
    · by_cases hyu : y = u
      · subst hyu; exact hy.symm.trans (congrArg φ (Subtype.ext Sym2.eq_swap))
      · exact (hdisj x y hux hvy hxv hyu (hx.trans hy.symm)).elim
  · rintro rfl
    exact ⟨⟨v, huv, rfl⟩, ⟨u, huv.symm, φ.get_comm _ _ huv.symm⟩⟩

private lemma exists_twoStars_V0 {m : ℕ} (hm3 : 3 ≤ m) (hm_odd : Odd m) :
    let V0 := Option (Fin m) ⊕ Option (Fin m)
    let C0 := (Fin m ⊕ Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Unit)
    ∃ φ : (completeGraph V0).EdgeLabeling C0,
      (completeGraph V0).IsRichNeighborEdgeColoring φ ∧
        (∀ i : Fin m, ((completeGraph V0).richEdgeSubgraph φ).Adj
          (Sum.inl none) (Sum.inl (some i))) ∧
        (∀ j : Fin m, ((completeGraph V0).richEdgeSubgraph φ).Adj
          (Sum.inr none) (Sum.inr (some j))) := by
  intro V0 C0
  have : NeZero m := ⟨by omega⟩
  have heven : Even (Fintype.card (Option (Fin m))) := by
    rw [Fintype.card_option, Fintype.card_fin]; obtain ⟨k, rfl⟩ := hm_odd; exact ⟨k + 1, by omega⟩
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card heven
  let ψPair := ((⊤ : SimpleGraph (Option (Fin m))).equivLineGraphColoring
    (Fin (Fintype.card (Option (Fin m)) - 1))).symm hH.lineGraphColoring
  let ψ₀ : (completeGraph (Option (Fin m))).EdgeLabeling
      (Fin (Fintype.card (Option (Fin m)) - 1)) := ψPair.1
  have hψ₀ : (completeGraph (Option (Fin m))).IsProperEdgeColoring ψ₀ := ψPair.2
  have hdim : Fintype.card (Option (Fin m)) - 1 = m := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  let eψ := (Fin.castOrderIso hdim).toEquiv
  let ψ : (completeGraph (Option (Fin m))).EdgeLabeling (Fin m) := ψ₀.compRight eψ
  have hψ : (completeGraph (Option (Fin m))).IsProperEdgeColoring ψ :=
    hψ₀.compRight_of_injective eψ.injective
  let φ : (completeGraph V0).EdgeLabeling C0 :=
    SimpleGraph.EdgeLabeling.mk (twoStarsRaw ψ) (twoStarsRaw_symm ψ)
  let swapV : V0 ≃ V0 := ⟨Sum.swap, Sum.swap, Sum.swap_swap, Sum.swap_swap⟩
  let eSwap : completeGraph V0 ≃g completeGraph V0 := SimpleGraph.Iso.completeGraph swapV
  let swapC : C0 ≃ C0 := twoStarsSwapC m
  have hswap_eq : φ.pullback eSwap.toHom = φ.compRight swapC := by
    refine SimpleGraph.EdgeLabeling.ext_get fun x y hxy ↦ ?_
    change twoStarsRaw ψ (Sum.swap x) (Sum.swap y) _ = swapC (twoStarsRaw ψ x y hxy)
    rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
      first | exact (hxy rfl).elim | simp [twoStarsRaw, swapC, twoStarsSwapC, add_comm]
  have hψ_inj := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hψ
  have hprop_inl : ∀ x : Option (Fin m), ∀ w₁ w₂ : V0,
      ∀ h₁ : (completeGraph V0).Adj (Sum.inl x) w₁,
      ∀ h₂ : (completeGraph V0).Adj (Sum.inl x) w₂,
      φ.get (Sum.inl x) w₁ h₁ = φ.get (Sum.inl x) w₂ h₂ → w₁ = w₂ := by
    intro x w₁ w₂ h₁ h₂ hcol
    change twoStarsRaw ψ (Sum.inl x) w₁ h₁ = twoStarsRaw ψ (Sum.inl x) w₂ h₂ at hcol
    rcases x with _ | i <;> rcases w₁ with (_ | i₁) | (_ | j₁) <;>
      rcases w₂ with (_ | i₂) | (_ | j₂) <;> dsimp [twoStarsRaw] at hcol
    all_goals first
      | rfl | exact (h₁ rfl).elim | exact (h₂ rfl).elim
      | exact congrArg (fun k ↦ Sum.inl (some k)) (Sum.inl.inj (Sum.inr.inj hcol))
      | exact congrArg (fun k ↦ Sum.inr (some k))
          (Option.some.inj (hψ_inj none (some j₁) (some j₂) _ _ (Sum.inl.inj (Sum.inl.inj hcol))))
      | exact congrArg (fun k ↦ Sum.inl (some k)) (Option.some.inj
          (hψ_inj (some i) (some i₁) (some i₂) _ _ (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hcol)))))
      | exact congrArg (fun k ↦ Sum.inr (some k))
          (add_left_cancel (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj hcol))))
      | (have h := hψ_inj (some i) none (some i₂) (fun h ↦ by cases h)
          (fun h ↦ h₂ (by cases h; rfl))
          ((ψ.get_comm none (some i) _).trans (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hcol))))
         cases h)
      | (have h := hψ_inj (some i) (some i₁) none (fun h ↦ h₁ (by cases h; rfl))
          (fun h ↦ by cases h)
          ((Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hcol))).trans
            (ψ.get_comm none (some i) _).symm)
         cases h)
      | (cases hcol)
  have hprop : (completeGraph V0).IsProperEdgeColoring φ := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro x w₁ w₂ h₁ h₂ hcol
    rcases x with x | x
    · exact hprop_inl x w₁ w₂ h₁ h₂ hcol
    · have h1' : (completeGraph V0).Adj (Sum.inl x) (swapV w₁) :=
        fun h ↦ h₁ (swapV.injective (by simpa [swapV] using h))
      have h2' : (completeGraph V0).Adj (Sum.inl x) (swapV w₂) :=
        fun h ↦ h₂ (swapV.injective (by simpa [swapV] using h))
      have hpull : ∀ (w : V0) (hw : (completeGraph V0).Adj (Sum.inr x) w)
          (hw' : (completeGraph V0).Adj (Sum.inl x) (swapV w)),
          (φ.pullback eSwap.toHom).get (Sum.inl x) (swapV w) hw' = φ.get (Sum.inr x) w hw :=
        fun w _ _ ↦ by rcases w with w | w <;> rfl
      have hcol' : φ.get (Sum.inl x) (swapV w₁) h1' = φ.get (Sum.inl x) (swapV w₂) h2' :=
        swapC.injective (by
          change (φ.compRight swapC).get (Sum.inl x) (swapV w₁) h1' =
            (φ.compRight swapC).get (Sum.inl x) (swapV w₂) h2'
          rw [← hswap_eq, hpull w₁ h₁ h1', hpull w₂ h₂ h2']
          exact hcol)
      exact swapV.injective (hprop_inl x (swapV w₁) (swapV w₂) h1' h2' hcol')
  have hrich_a : ∀ i : Fin m,
      (completeGraph V0).IsRichEdge φ ⟨s(Sum.inl none, Sum.inl (some i)), fun h ↦ by cases h⟩ :=
    fun i ↦ isRichEdge_of_disjoint_colors hprop (fun h ↦ by cases h) fun x y h₁ h₂ _ hy heq ↦ by
      change twoStarsRaw ψ (Sum.inl none) x h₁ = twoStarsRaw ψ (Sum.inl (some i)) y h₂ at heq
      rcases x with (_ | _) | (_ | _) <;> rcases y with (_ | _) | (_ | _) <;>
        first | exact (h₁ rfl).elim | exact (hy rfl).elim | (dsimp [twoStarsRaw] at heq; cases heq)
  have hrich_b : ∀ j : Fin m,
      (completeGraph V0).IsRichEdge φ ⟨s(Sum.inr none, Sum.inr (some j)), fun h ↦ by cases h⟩ :=
    fun j ↦ by
      have hrich' : (completeGraph V0).IsRichEdge (φ.pullback eSwap.toHom)
          ⟨s(Sum.inl none, Sum.inl (some j)), fun h ↦ by cases h⟩ := by
        rw [hswap_eq]; exact (hrich_a j).comp_of_injective swapC.injective
      have hr := (SimpleGraph.Iso.isRichEdge_iff eSwap φ _).mp hrich'
      have heq_e : eSwap.lineGraph ⟨s(Sum.inl none, Sum.inl (some j)), fun h ↦ by cases h⟩ =
          ⟨s(Sum.inr none, Sum.inr (some j)), fun h ↦ by cases h⟩ := Subtype.ext (by
        change Sym2.map eSwap s(Sum.inl none, Sum.inl (some j)) = s(Sum.inr none, Sum.inr (some j))
        simp [eSwap, SimpleGraph.Iso.completeGraph, swapV])
      rwa [heq_e] at hr
  have hrn : (completeGraph V0).IsRichNeighborEdgeColoring φ := by
    rw [SimpleGraph.isRichNeighborEdgeColoring_iff]
    refine ⟨hprop, fun ⟨s, hs⟩ _ ↦ ?_⟩
    let other : Fin m → Fin m := fun i ↦ if i = 0 then ⟨1, by omega⟩ else 0
    have hother : ∀ i : Fin m, other i ≠ i := fun i ↦ by
      dsimp [other]
      split_ifs with h
      · intro he
        have hv := congrArg Fin.val (he.trans h)
        change 1 = (0 : Fin m).val at hv
        simp at hv
      · exact Ne.symm h
    have lg_adj : ∀ {u v w : V0} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
        (completeGraph V0).lineGraph.Adj ⟨s(u, v), huv⟩ ⟨s(u, w), huw⟩ :=
      @fun u v w huv huw hvw ↦ SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h1⟩ | ⟨h1, _⟩
        exacts [hvw h1, huw h1], u, by simp, by simp⟩
    have step_inl : ∀ (x : Option (Fin m)) (y : V0) (hxy : Sum.inl x ≠ y),
        ∃ f, (completeGraph V0).lineGraph.Adj ⟨s(Sum.inl x, y), hxy⟩ f ∧
          (completeGraph V0).IsRichEdge φ f := fun x y hxy ↦ by
      rcases x with _ | i
      · let i' : Fin m := match y with | Sum.inl (some j) => other j | _ => 0
        have hi' : y ≠ Sum.inl (some i') := by
          rcases y with (_ | j) | (_ | j)
          · exact (hxy rfl).elim
          · exact fun h ↦ hother j (Option.some.inj (Sum.inl.inj h)).symm
          · simp
          · simp
        exact ⟨_, lg_adj hxy (fun h ↦ by cases h) hi', hrich_a i'⟩
      · rcases eq_or_ne y (Sum.inl none) with rfl | hyn
        · refine ⟨_, ?_, hrich_a (other i)⟩
          simpa [Sym2.eq_swap] using lg_adj (u := Sum.inl none) (v := Sum.inl (some i))
            (w := Sum.inl (some (other i))) (fun h ↦ by cases h) (fun h ↦ by cases h)
            fun h ↦ hother i (Option.some.inj (Sum.inl.inj h)).symm
        · refine ⟨_, ?_, hrich_a i⟩
          simpa [Sym2.eq_swap] using lg_adj hxy (fun h ↦ by cases h) hyn
    induction s using Sym2.inductionOn with
    | hf x y =>
      have hxy : x ≠ y := (completeGraph V0).mem_edgeSet.mp hs
      rcases x with x' | x'
      · exact step_inl x' y hxy
      · have hxy' : Sum.inl x' ≠ swapV y := fun h ↦
          hxy (swapV.injective (by simpa [swapV] using h))
        obtain ⟨f, hlg, hfr⟩ := step_inl x' (swapV y) hxy'
        have he_eq : eSwap.lineGraph ⟨s(Sum.inl x', swapV y), hxy'⟩ = ⟨s(Sum.inr x', y), hxy⟩ :=
          Subtype.ext (by rcases y with y | y <;> rfl)
        refine ⟨eSwap.lineGraph f, he_eq ▸ eSwap.lineGraph.map_rel_iff.mpr hlg,
          (SimpleGraph.Iso.isRichEdge_iff eSwap φ f).mp ?_⟩
        rw [hswap_eq]; exact hfr.comp_of_injective swapC.injective
  exact ⟨φ, hrn, fun i ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨(fun h ↦ by cases h), hrich_a i⟩,
    fun j ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨(fun h ↦ by cases h), hrich_b j⟩⟩

/-- Explicit two-star coloring for `n ≥ 8`, `4 ∣ n`: constructs a rich-neighbor `(2 * n - 3)`-edge
coloring of `K_n` together with disjoint leaf sets `A, B` of size `n / 2 - 1` partitioning
`univ \ {a, b}` such that every `a-x` (`x ∈ A`) and `b-y` (`y ∈ B`) is rich. -/
theorem exists_twoStars_of_four_dvd {n : ℕ} (hn : 8 ≤ n) (hmod : n % 4 = 0) :
    ∃ (φ : (completeGraph (Fin n)).EdgeLabeling (Fin (2 * n - 3)))
      (a b : Fin n) (A B : Finset (Fin n)),
      (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ ∧
      a ≠ b ∧ Disjoint A B ∧ a ∉ A ∧ a ∉ B ∧ b ∉ A ∧ b ∉ B ∧
      A.card = n / 2 - 1 ∧ B.card = n / 2 - 1 ∧
      insert a (insert b (A ∪ B)) = Finset.univ ∧
      (∀ x ∈ A, ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj a x) ∧
      (∀ y ∈ B, ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj b y) ∧
      nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) ≤ 2 := by
  classical
  let m := n / 2 - 1
  let V0 := Option (Fin m) ⊕ Option (Fin m)
  let C0 := (Fin m ⊕ Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Unit)
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  have hm_odd : Odd m := ⟨(m - 1) / 2, by dsimp [m]; omega⟩
  obtain ⟨φ₀, hφ₀, hstar_a, hstar_b⟩ := exists_twoStars_V0 (m := m) hm3 hm_odd
  have hcardV : Fintype.card (Fin n) = Fintype.card V0 := by
    simp only [V0, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hcardC : Fintype.card C0 = 2 * n - 3 := by
    simp only [C0, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  let eV : completeGraph (Fin n) ≃g completeGraph V0 :=
    SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq hcardV)
  let eC : C0 ≃ Fin (2 * n - 3) := Fintype.equivFinOfCardEq hcardC
  let φ : (completeGraph (Fin n)).EdgeLabeling (Fin (2 * n - 3)) :=
    (φ₀.compRight eC).pullback eV.toHom
  have hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ := by
    rw [SimpleGraph.Iso.isRichNeighborEdgeColoring_iff]; exact hφ₀.comp_of_injective eC.injective
  have hinjV := eV.symm.injective
  let a : Fin n := eV.symm (Sum.inl none)
  let b : Fin n := eV.symm (Sum.inr none)
  let A : Finset (Fin n) := Finset.univ.image fun i : Fin m ↦ eV.symm (Sum.inl (some i))
  let B : Finset (Fin n) := Finset.univ.image fun j : Fin m ↦ eV.symm (Sum.inr (some j))
  have hab : a ≠ b := fun h ↦ by cases hinjV h
  have haA : a ∉ A := by
    intro h; obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases hinjV h'
  have haB : a ∉ B := by
    intro h; obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases hinjV h'
  have hbA : b ∉ A := by
    intro h; obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases hinjV h'
  have hbB : b ∉ B := by
    intro h; obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases hinjV h'
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h2
    cases hinjV h'
  have hAcard : A.card = n / 2 - 1 := by
    dsimp [A]; rw [Finset.card_image_of_injective _ fun _ _ h ↦ Option.some.inj (Sum.inl.inj
      (hinjV h)), Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = n / 2 - 1 := by
    dsimp [B]; rw [Finset.card_image_of_injective _ fun _ _ h ↦ Option.some.inj (Sum.inr.inj
      (hinjV h)), Finset.card_univ, Fintype.card_fin]
  have huniv : insert a (insert b (A ∪ B)) = Finset.univ := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨y, rfl⟩ : ∃ y : V0, eV.symm y = x := ⟨eV x, by simp⟩
    rcases y with (_ | i) | (_ | j)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
  let R := (completeGraph (Fin n)).richEdgeSubgraph φ
  have pull_adj : ∀ {c v : Fin n} {c₀ v₀ : V0} (hc : eV c = c₀) (hv : eV v = v₀)
      (hcv0 : c₀ ≠ v₀), (completeGraph V0).IsRichEdge φ₀ ⟨s(c₀, v₀), hcv0⟩ → R.Adj c v := by
    intro c v c₀ v₀ hc hv hcv0 hr
    have hcv : c ≠ v := fun h ↦ hcv0 (hc.symm.trans ((congrArg eV h).trans hv))
    refine SimpleGraph.richEdgeSubgraph_adj.mpr
      ⟨hcv, (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr ?_⟩
    have he_eq : eV.lineGraph ⟨s(c, v), hcv⟩ = ⟨s(c₀, v₀), hcv0⟩ :=
      Subtype.ext (by change Sym2.map eV s(c, v) = s(c₀, v₀); simp [hc, hv])
    rw [he_eq]; exact hr.comp_of_injective eC.injective
  have hRa : ∀ x ∈ A, R.Adj a x := by
    rintro _ hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact pull_adj (by simp [a]) (by simp) (fun h ↦ by cases h)
      (SimpleGraph.richEdgeSubgraph_adj.mp (hstar_a i)).2
  have hRb : ∀ y ∈ B, R.Adj b y := by
    rintro _ hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact pull_adj (by simp [b]) (by simp) (fun h ↦ by cases h)
      (SimpleGraph.richEdgeSubgraph_adj.mp (hstar_b j)).2
  have hcount : nontrivialComponentCount R ≤ 2 := by
    have hcov : ∀ v : Fin n, R.connectedComponentMk v = R.connectedComponentMk a ∨
        R.connectedComponentMk v = R.connectedComponentMk b := fun v ↦ by
      have hv : v ∈ insert a (insert b (A ∪ B)) := by rw [huniv]; exact Finset.mem_univ v
      rcases Finset.mem_insert.mp hv with rfl | hv; · exact Or.inl rfl
      rcases Finset.mem_insert.mp hv with rfl | hv; · exact Or.inr rfl
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Or.inl (SimpleGraph.ConnectedComponent.sound (hRa v hv).symm.reachable)
      · exact Or.inr (SimpleGraph.ConnectedComponent.sound (hRb v hv).symm.reachable)
    have hsub : (Finset.univ : Finset R.ConnectedComponent) ⊆
        {R.connectedComponentMk a, R.connectedComponentMk b} := fun K _ ↦ by
      induction K using SimpleGraph.ConnectedComponent.ind with | _ v => simpa using hcov v
    exact (nontrivialComponentCount_le_card R).trans <| by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  exact ⟨φ, a, b, A, B, hφ, hab, hdisj, haA, haB, hbA, hbB, hAcard, hBcard, huniv, hRa, hRb, hcount⟩

/-- For `n ≥ 8` divisible by `4`, `K_n` admits an optimal rich-neighbor `(2 * n - 3)`-edge
coloring whose rich-edge subgraph has at most `2` nontrivial components. -/
theorem exists_optimal_twoStars_of_four_dvd {n : ℕ} (hn : 8 ≤ n) (hmod : n % 4 = 0) :
    ∃ φ : (completeGraph (Fin n)).EdgeLabeling (Fin (2 * n - 3)),
      (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ ∧
        nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) ≤ 2 := by
  obtain ⟨φ, _, _, _, _, hφ, _, _, _, _, _, _, _, _, _, _, _, hcount⟩ :=
    exists_twoStars_of_four_dvd hn hmod
  exact ⟨φ, hφ, hcount⟩

/-- Exact rich-neighbor chromatic index `rn(K_n) = 2 * n - 3` for `n ≥ 8` divisible by `4`. -/
theorem richNeighborChromaticIndex_completeGraph_of_four_dvd {n : ℕ} (hn : 8 ≤ n)
    (hmod : n % 4 = 0) :
    (completeGraph (Fin n)).richNeighborChromaticIndex = ((2 * n - 3 : ℕ) : ℕ∞) := by
  obtain ⟨φ, hφ, _⟩ := exists_optimal_twoStars_of_four_dvd hn hmod
  exact le_antisymm (SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨φ, hφ⟩)
    (two_mul_sub_three_le_richNeighborChromaticIndex_completeGraph (by omega))

end TwoStars

end Papers.arxiv_2610_21036
