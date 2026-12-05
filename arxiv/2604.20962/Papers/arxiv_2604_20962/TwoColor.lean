module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Bitonti, Emma Hogan, and Tommy Walker
Mackay, "Sharp bounds for covering with large cliques and independent sets", arXiv:2604.20962v1,
https://arxiv.org/abs/2604.20962v1. Original paper copyright (c) 2026 Veronica Bitonti, Emma Hogan,
and Tommy Walker Mackay, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2604_20962.Defs

import Papers.arxiv_2604_20962.CliqueOptimization

/-!
# Sharp Two-Color Bounds and the Feige–Pauzner Conjecture

This module proves the sharp lower bound and integrality attainment for the minimum order
$n(k_1, k_2)$ of a $(k_1, k_2)$-enabling graph, deduces the exact diagonal formula
$n(k, k) = 4k - 4$, constructs Feige and Pauzner's balanced $P_4$ blow-up, and establishes
Conjecture 1.1 ($k(n) = \lfloor n / 4 \rfloor + 1$) from Veronica Bitonti, Emma Hogan, and Tommy
Walker Mackay, *Sharp bounds for covering with large cliques and independent sets*
(`arXiv:2604.20962v1`).

## Main declarations

* `Papers.arxiv_2604_20962.IsBiEnabling.sq_sqrt_add_sqrt_le_card`,
  `Papers.arxiv_2604_20962.sq_sqrt_add_sqrt_le_biEnablingOrder`: Lower bound
  $(\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2 \le |V|$ for any finite $(k_1, k_2)$-enabling graph
  ($k_1, k_2 \ge 2$) and the resulting bound on `biEnablingOrder k₁ k₂`.
* `Papers.arxiv_2604_20962.biregularEnablingGraph`,
  `Papers.arxiv_2604_20962.isBiEnabling_biregularEnablingGraph`: Explicit $(g a b, g a^2)$-biregular
  cyclic-interval blow-up graph on $g (a + b)^2$ vertices that is
  $(1 + g a^2, 1 + g b^2)$-enabling for all $g, a, b \ge 1$.
* `Papers.arxiv_2604_20962.exists_fin_isBiEnabling_of_sq_sqrt_add_sqrt_eq`: Existence of an
  $n$-vertex $(k_1, k_2)$-enabling graph whenever $n = (\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2$ is an
  integer.
* `Papers.arxiv_2604_20962.biEnablingOrder_eq_of_sq_sqrt_add_sqrt_int`,
  `Papers.arxiv_2604_20962.biEnablingOrder_lower_and_eq_of_int`: Main two-color theorem giving
  $n(k_1, k_2) \ge (\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2$ with equality whenever the right-hand side
  is an integer.
* `Papers.arxiv_2604_20962.biEnablingOrder_diag`: Exact diagonal value $n(k, k) = 4k - 4$ for
  $k \ge 2$.
* `Papers.arxiv_2604_20962.p4BlowupGraph`, `Papers.arxiv_2604_20962.isEnabling_p4BlowupGraph`,
  `Papers.arxiv_2604_20962.maxEnablingSize_eq_div_four_add_one`: Balanced $P_4$ blow-up on `Fin n`
  and proof of the Feige–Pauzner conjecture $k(n) = \lfloor n / 4 \rfloor + 1$ for all $n > 0$.
* `Papers.arxiv_2604_20962.biEnablingOrder_three_nine`: Concrete evaluation $n(3, 9) = 18$.

## Source correspondence

Source file: `main.tex` (`arXiv:2604.20962v1`):

* Lemma 2.6 (`\label{lem:lowerbound}`, `main.tex` lines 339–354):
  `Papers.arxiv_2604_20962.IsBiEnabling.sq_sqrt_add_sqrt_le_card`,
  `Papers.arxiv_2604_20962.sq_sqrt_add_sqrt_le_biEnablingOrder`.
* Lemma 2.7 (`\label{lem:eq_if_int}`, `main.tex` lines 358–376):
  `Papers.arxiv_2604_20962.biregularEnablingGraph`,
  `Papers.arxiv_2604_20962.isBiEnabling_biregularEnablingGraph`,
  `Papers.arxiv_2604_20962.exists_fin_isBiEnabling_of_sq_sqrt_add_sqrt_eq`.
* Theorem 1.2 (`\label{thm:main}`, `main.tex` lines 123–128 and 385):
  `Papers.arxiv_2604_20962.biEnablingOrder_eq_of_sq_sqrt_add_sqrt_int`,
  `Papers.arxiv_2604_20962.biEnablingOrder_lower_and_eq_of_int`.
* Conjecture 1.1 and diagonal corollary (`\label{conj:feige_conjecture}`, `main.tex` lines 104 and
  116–130): `Papers.arxiv_2604_20962.biEnablingOrder_diag`,
  `Papers.arxiv_2604_20962.p4BlowupGraph`, `Papers.arxiv_2604_20962.isEnabling_p4BlowupGraph`,
  `Papers.arxiv_2604_20962.maxEnablingSize_eq_div_four_add_one`.
* Figure 1 (`\label{fig:2_colour_construction}`, `main.tex` lines 375–383 and `example1.tex`):
  `Papers.arxiv_2604_20962.biEnablingOrder_three_nine`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2604_20962

/-! ### Lower bound via minimax clique mass and Sedrakyan's inequality -/

section LowerBound

/-- Every finite $(k_1, k_2)$-enabling graph with $k_1, k_2 \ge 2$ has at least
$(\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2$ vertices. -/
theorem IsBiEnabling.sq_sqrt_add_sqrt_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (hG : IsBiEnabling G k₁ k₂) :
    (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2 ≤ (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := hG.nonempty
  choose R hR using fun v : V ↦ hG.exists_isNClique v
  have hexB : ∀ v : V, ∃ I : Finset V, v ∈ I ∧ Gᶜ.IsNClique k₂ I := fun v ↦ by
    obtain ⟨I, hvI, hI⟩ := hG.exists_isNIndepSet v
    exact ⟨I, hvI, G.isNClique_compl.mpr hI⟩
  choose B hB using hexB
  have hdisj : Disjoint G Gᶜ := SimpleGraph.disjoint_left.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁
  let 𝓡 : Finset (Finset V) := Finset.univ.image R
  have h𝓡 : 𝓡.Nonempty := Finset.univ_nonempty.image R
  let 𝓑 : Finset (Finset V) := Finset.univ.image B
  have h𝓑 : 𝓑.Nonempty := Finset.univ_nonempty.image B
  have hk₁_pos : 1 ≤ k₁ := by omega
  have hk₂_pos : 1 ≤ k₂ := by omega
  have hR_card : ∀ X ∈ 𝓡, #X = k₁ := fun X hX ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hX
    exact (hR v).2.card_eq
  have hB_card : ∀ Y ∈ 𝓑, #Y = k₂ := fun Y hY ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hY
    exact (hB v).2.card_eq
  let δ₁ : ℝ := minimaxCliqueMass 𝓡 h𝓡
  let δ₂ : ℝ := minimaxCliqueMass 𝓑 h𝓑
  have hδ₁_pos : 0 < δ₁ := minimaxCliqueMass_pos h𝓡 hk₁_pos hR_card
  have hδ₂_pos : 0 < δ₂ := minimaxCliqueMass_pos h𝓑 hk₂_pos hB_card
  have hsum : δ₁ + δ₂ ≤ 1 := minimaxCliqueMass_add_le_one_of_disjoint hdisj hk₁ hk₂ hR hB
  have h1δ₁_pos : 0 < 1 - δ₁ := by linarith
  have hcard_ge :
      (k₁ : ℝ) / δ₁ + (k₂ : ℝ) / (1 - δ₁) - 1 / (δ₁ * (1 - δ₁)) ≤ (Fintype.card V : ℝ) :=
    card_ge_of_disjoint_cliqueFamilies hdisj hk₁_pos hk₂_pos hR hB le_rfl (by linarith)
  let s₁ : ℝ := Real.sqrt ((k₁ : ℝ) - 1)
  let s₂ : ℝ := Real.sqrt ((k₂ : ℝ) - 1)
  have hs₁_sq : s₁ ^ 2 = (k₁ : ℝ) - 1 := by
    have hk₁_real : (2 : ℝ) ≤ k₁ := Nat.ofNat_le_cast.mpr hk₁
    exact Real.sq_sqrt (by linarith)
  have hs₂_sq : s₂ ^ 2 = (k₂ : ℝ) - 1 := by
    have hk₂_real : (2 : ℝ) ≤ k₂ := Nat.ofNat_le_cast.mpr hk₂
    exact Real.sq_sqrt (by linarith)
  have hsed : (s₁ + s₂) ^ 2 ≤ (k₁ : ℝ) / δ₁ + (k₂ : ℝ) / (1 - δ₁) - 1 / (δ₁ * (1 - δ₁)) := by
    have hden_pos : 0 < δ₁ * (1 - δ₁) := mul_pos hδ₁_pos h1δ₁_pos
    have hfrac :
        (k₁ : ℝ) / δ₁ + (k₂ : ℝ) / (1 - δ₁) - 1 / (δ₁ * (1 - δ₁)) =
          (s₁ ^ 2 * (1 - δ₁) + s₂ ^ 2 * δ₁) / (δ₁ * (1 - δ₁)) := by
      rw [hs₁_sq, hs₂_sq]
      field_simp [hδ₁_pos.ne', h1δ₁_pos.ne']
      ring
    rw [hfrac, le_div_iff₀ hden_pos]
    nlinarith [sq_nonneg (s₁ * (1 - δ₁) - s₂ * δ₁)]
  exact hsed.trans hcard_ge

/-- For all $k_1, k_2 \ge 2$, the minimum order of a $(k_1, k_2)$-enabling graph satisfies
$(\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2 \le \mathrm{biEnablingOrder}(k_1, k_2)$. -/
theorem sq_sqrt_add_sqrt_le_biEnablingOrder {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) :
    (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2 ≤
      (biEnablingOrder k₁ k₂ : ℝ) := by
  obtain ⟨G, hG⟩ := exists_isBiEnabling_biEnablingOrder (k₁ := k₁) (k₂ := k₂) (by omega) (by omega)
  simpa using hG.sq_sqrt_add_sqrt_le_card hk₁ hk₂

end LowerBound

/-! ### Extremal biregular cyclic-interval blow-up construction -/

section BiregularConstruction

private lemma exists_isNClique_of_isClique_le {V : Type*} {G : SimpleGraph V} {K : Finset V}
    {v : V} {k : ℕ} (hv : v ∈ K) (hK : G.IsClique K) (hk : 1 ≤ k) (hle : k ≤ #K) :
    ∃ C : Finset V, v ∈ C ∧ G.IsNClique k C := by
  classical
  have herase : k - 1 ≤ #(K.erase v) := by
    rw [Finset.card_erase_of_mem hv]
    omega
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq herase
  have hvS : v ∉ S := fun hmem ↦ Finset.notMem_erase v K (hS hmem)
  have hsub : ((insert v S : Finset V) : Set V) ⊆ K :=
    Finset.coe_subset.mpr (Finset.insert_subset_iff.mpr ⟨hv, hS.trans (Finset.erase_subset v K)⟩)
  refine ⟨insert v S, Finset.mem_insert_self v S, hK.subset hsub, ?_⟩
  rw [Finset.card_insert_of_notMem hvS, hScard]
  omega

private lemma exists_isNIndepSet_of_isIndepSet_le {V : Type*} {G : SimpleGraph V} {K : Finset V}
    {v : V} {k : ℕ} (hv : v ∈ K) (hK : G.IsIndepSet K) (hk : 1 ≤ k) (hle : k ≤ #K) :
    ∃ I : Finset V, v ∈ I ∧ G.IsNIndepSet k I := by
  have hK' : Gᶜ.IsClique K := fun x hx y hy hxy ↦ ⟨hxy, hK hx hy hxy⟩
  obtain ⟨I, hvI, hI⟩ := exists_isNClique_of_isClique_le hv hK' hk hle
  exact ⟨I, hvI, G.isNClique_compl.mp hI⟩

/-- Explicit $(g a b, g a^2)$-biregular cyclic-interval blow-up graph on
$(\mathrm{ZMod}(a + b) \times \mathrm{Fin}(g a)) \oplus
(\mathrm{ZMod}(a + b) \times \mathrm{Fin}(g b))$, in which the left part induces a complete graph,
the right part induces an independent set, and a left vertex $(i, x)$ is adjacent to a right vertex
$(j, y)$ if and only if $(j - i).\mathrm{val} < a$. -/
def biregularEnablingGraph (g a b : ℕ) :
    SimpleGraph ((ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b))) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => u ≠ v
    | .inl u, .inr v => (v.1 - u.1).val < a
    | .inr v, .inl u => (v.1 - u.1).val < a
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact h rfl
    · exact h⟩

/-- Definitional unfolding of `Papers.arxiv_2604_20962.biregularEnablingGraph`. -/
theorem biregularEnablingGraph_def (g a b : ℕ) :
    biregularEnablingGraph g a b =
      { Adj := fun x y ↦
          match x, y with
          | .inl u, .inl v => u ≠ v
          | .inl u, .inr v => (v.1 - u.1).val < a
          | .inr v, .inl u => (v.1 - u.1).val < a
          | .inr _, .inr _ => False
        symm := ⟨by
          intro x y h
          cases x <;> cases y
          · exact h.symm
          · exact h
          · exact h
          · exact h⟩
        loopless := ⟨by
          intro x h
          cases x
          · exact h rfl
          · exact h⟩ } := by
  rfl

@[simp, grind =]
theorem biregularEnablingGraph_adj (g a b : ℕ)
    (x y : (ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b))) :
    (biregularEnablingGraph g a b).Adj x y ↔
      match x, y with
      | .inl u, .inl v => u ≠ v
      | .inl u, .inr v => (v.1 - u.1).val < a
      | .inr v, .inl u => (v.1 - u.1).val < a
      | .inr _, .inr _ => False :=
  Iff.rfl

private lemma card_zmod_val_lt {a b : ℕ} [NeZero (a + b)] :
    #(Finset.univ.filter (fun z : ZMod (a + b) ↦ z.val < a)) = a := by
  let emb : Fin a ↪ ZMod (a + b) :=
    ⟨fun r ↦ (r.val : ZMod (a + b)), fun r₁ r₂ h ↦ by
      apply Fin.ext
      dsimp only at h
      have h1 : ((r₁.val : ZMod (a + b))).val = r₁.val := ZMod.val_natCast_of_lt (by omega)
      have h2 : ((r₂.val : ZMod (a + b))).val = r₂.val := ZMod.val_natCast_of_lt (by omega)
      rw [← h1, ← h2, h]⟩
  have hset : Finset.univ.filter (fun z : ZMod (a + b) ↦ z.val < a) = Finset.univ.map emb := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hz ↦ ⟨⟨z.val, hz⟩, ZMod.natCast_zmod_val z⟩, ?_⟩
    rintro ⟨r, rfl⟩
    change ((r.val : ZMod (a + b))).val < a
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact r.isLt
  exact (congrArg Finset.card hset).trans (by simp)

private lemma card_zmod_sub_val_lt_left {a b : ℕ} [NeZero (a + b)] (j : ZMod (a + b)) :
    #(Finset.univ.filter (fun i : ZMod (a + b) ↦ (j - i).val < a)) = a := by
  have hbij :
      #(Finset.univ.filter (fun i : ZMod (a + b) ↦ (j - i).val < a)) =
        #(Finset.univ.filter (fun z : ZMod (a + b) ↦ z.val < a)) := by
    refine Finset.card_bij (fun i _ ↦ j - i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) fun z hz ↦ ?_
    · simpa using (Finset.mem_filter.mp hi).2
    · exact sub_right_injective h
    · refine ⟨j - z, ?_, sub_sub_cancel j z⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [sub_sub_cancel] using (Finset.mem_filter.mp hz).2⟩
  rw [hbij, card_zmod_val_lt]

private lemma card_zmod_sub_val_ge_right {a b : ℕ} [NeZero (a + b)] (i : ZMod (a + b)) :
    #(Finset.univ.filter (fun j : ZMod (a + b) ↦ a ≤ (j - i).val)) = b := by
  let S_lt : Finset (ZMod (a + b)) := Finset.univ.filter (fun j : ZMod (a + b) ↦ (j - i).val < a)
  let S_ge : Finset (ZMod (a + b)) := Finset.univ.filter (fun j : ZMod (a + b) ↦ a ≤ (j - i).val)
  have hlt : #S_lt = a := by
    have hbij : #S_lt = #(Finset.univ.filter (fun z : ZMod (a + b) ↦ z.val < a)) := by
      refine Finset.card_bij (fun j _ ↦ j - i) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) fun z hz ↦ ?_
      · simpa [S_lt] using (Finset.mem_filter.mp hj).2
      · exact sub_left_injective h
      · refine ⟨z + i, ?_, add_sub_cancel_right z i⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [add_sub_cancel_right] using (Finset.mem_filter.mp hz).2⟩
    rw [hbij, card_zmod_val_lt]
  have hdisj : Disjoint S_lt S_ge := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    omega
  have hunion : S_lt ∪ S_ge = Finset.univ := by
    ext j
    simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge _ _
  have hcard_u : #(S_lt ∪ S_ge) = a + b := by
    rw [hunion, Finset.card_univ, ZMod.card]
  rw [Finset.card_union_of_disjoint hdisj, hlt] at hcard_u
  dsimp only [S_ge] at hcard_u
  omega

/-- For all $g, a, b \ge 1$, the biregular cyclic-interval blow-up `biregularEnablingGraph g a b`
is $(1 + g a^2, 1 + g b^2)$-enabling. -/
theorem isBiEnabling_biregularEnablingGraph {g a b : ℕ} (hg : 1 ≤ g) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsBiEnabling (biregularEnablingGraph g a b) (1 + g * a ^ 2) (1 + g * b ^ 2) := by
  classical
  have : NeZero (a + b) := ⟨by omega⟩
  have hga_pos : 0 < g * a := Nat.mul_pos hg ha
  have : Nonempty ((ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b))) :=
    ⟨.inl (0, ⟨0, hga_pos⟩)⟩
  rw [isBiEnabling_iff_of_nonempty]
  let R_all : Finset ((ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b))) :=
    Finset.univ.map Function.Embedding.inl
  let B_all : Finset ((ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b))) :=
    Finset.univ.map Function.Embedding.inr
  have hR_cliq : (biregularEnablingGraph g a b).IsClique R_all := by
    intro z₁ hz₁ z₂ hz₂ hne'
    rcases Finset.mem_map.mp hz₁ with ⟨u₁, -, rfl⟩
    rcases Finset.mem_map.mp hz₂ with ⟨u₂, -, rfl⟩
    rw [biregularEnablingGraph_adj]
    exact fun hu ↦ hne' (congrArg Sum.inl hu)
  have hB_indep : (biregularEnablingGraph g a b).IsIndepSet B_all := by
    intro z₁ hz₁ z₂ hz₂ _
    rcases Finset.mem_map.mp hz₁ with ⟨v₁, -, rfl⟩
    rcases Finset.mem_map.mp hz₂ with ⟨v₂, -, rfl⟩
    simp [biregularEnablingGraph_adj]
  have hgab : 1 ≤ g * a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hR_card : 1 + g * a ^ 2 ≤ #R_all := by
    have hc : #R_all = (a + b) * (g * a) := by
      simp [R_all, ZMod.card]
    rw [hc]
    nlinarith
  have hB_card : 1 + g * b ^ 2 ≤ #B_all := by
    have hc : #B_all = (a + b) * (g * b) := by
      simp [B_all, ZMod.card]
    rw [hc]
    nlinarith
  intro w
  rcases w with u | v
  · refine ⟨?_, ?_⟩
    · exact exists_isNClique_of_isClique_le
        (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩) hR_cliq (by omega) hR_card
    · let S_B : Finset ((ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b))) :=
        ((Finset.univ.filter (fun j : ZMod (a + b) ↦ a ≤ (j - u.1).val)) ×ˢ
          (Finset.univ : Finset (Fin (g * b)))).map Function.Embedding.inr
      have hu_notMem : Sum.inl u ∉ S_B := by simp [S_B]
      refine ⟨insert (.inl u) S_B, Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro z₁ hz₁ z₂ hz₂ hne'
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₁S <;>
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂S
        · exact (hne' rfl).elim
        · rcases Finset.mem_map.mp hz₂S with ⟨w₂, hw₂, rfl⟩
          have hge : a ≤ (w₂.1 - u.1).val := (Finset.mem_filter.mp (Finset.mem_product.mp hw₂).1).2
          rw [biregularEnablingGraph_adj]
          exact not_lt.mpr hge
        · rcases Finset.mem_map.mp hz₁S with ⟨w₁, hw₁, rfl⟩
          have hge : a ≤ (w₁.1 - u.1).val := (Finset.mem_filter.mp (Finset.mem_product.mp hw₁).1).2
          rw [biregularEnablingGraph_adj]
          exact not_lt.mpr hge
        · rcases Finset.mem_map.mp hz₁S with ⟨w₁, -, rfl⟩
          rcases Finset.mem_map.mp hz₂S with ⟨w₂, -, rfl⟩
          simp [biregularEnablingGraph_adj]
      · rw [Finset.card_insert_of_notMem hu_notMem]
        have hc : #S_B = b * (g * b) := by
          simp [S_B, card_zmod_sub_val_ge_right u.1]
        rw [hc]
        ring
  · refine ⟨?_, ?_⟩
    · let S_R : Finset ((ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b))) :=
        ((Finset.univ.filter (fun i : ZMod (a + b) ↦ (v.1 - i).val < a)) ×ˢ
          (Finset.univ : Finset (Fin (g * a)))).map Function.Embedding.inl
      have hv_notMem : Sum.inr v ∉ S_R := by simp [S_R]
      refine ⟨insert (.inr v) S_R, Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro z₁ hz₁ z₂ hz₂ hne'
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₁S <;>
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂S
        · exact (hne' rfl).elim
        · rcases Finset.mem_map.mp hz₂S with ⟨w₂, hw₂, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_product.mp hw₂).1).2
        · rcases Finset.mem_map.mp hz₁S with ⟨w₁, hw₁, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_product.mp hw₁).1).2
        · rcases Finset.mem_map.mp hz₁S with ⟨w₁, -, rfl⟩
          rcases Finset.mem_map.mp hz₂S with ⟨w₂, -, rfl⟩
          rw [biregularEnablingGraph_adj]
          exact fun hw ↦ hne' (congrArg Sum.inl hw)
      · rw [Finset.card_insert_of_notMem hv_notMem]
        have hc : #S_R = a * (g * a) := by
          simp [S_R, card_zmod_sub_val_lt_left v.1]
        rw [hc]
        ring
    · exact exists_isNIndepSet_of_isIndepSet_le
        (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩) hB_indep (by omega) hB_card

private lemma dvd_of_sq_dvd_sq {g s : ℕ} (hg : 1 ≤ g) (hdvd : g ^ 2 ∣ s ^ 2) : g ∣ s := by
  obtain ⟨g', s', hg', hs', hunit⟩ := extract_gcd g s
  let c : ℕ := GCDMonoid.gcd g s
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hg0 : g = 0 := by
      change g = c * g' at hg'
      rw [hc0, zero_mul] at hg'
      exact hg'
    omega
  obtain ⟨q, hq⟩ := hdvd
  have hmul : c ^ 2 * s' ^ 2 = c ^ 2 * (g' ^ 2 * q) := by
    calc
      c ^ 2 * s' ^ 2 = (c * s') ^ 2 := (mul_pow c s' 2).symm
      _ = s ^ 2 := by rw [← hs']
      _ = g ^ 2 * q := hq
      _ = (c * g') ^ 2 * q := by rw [← hg']
      _ = c ^ 2 * (g' ^ 2 * q) := by ring
  have hc2_pos : 0 < c ^ 2 := pow_pos (Nat.pos_of_ne_zero hc_ne) 2
  have hg'2_dvd : g' ^ 2 ∣ s' ^ 2 := ⟨q, Nat.eq_of_mul_eq_mul_left hc2_pos hmul⟩
  have hg'2_dvd_one : g' ^ 2 ∣ 1 := by
    have h1 : g' ^ 2 ∣ GCDMonoid.gcd (g' ^ 2) (s' ^ 2) := dvd_gcd dvd_rfl hg'2_dvd
    have h2 : GCDMonoid.gcd (g' ^ 2) (s' ^ 2) ∣ GCDMonoid.gcd g' (s' ^ 2) ^ 2 :=
      gcd_pow_left_dvd_pow_gcd
    have h3 : GCDMonoid.gcd g' (s' ^ 2) ^ 2 ∣ (GCDMonoid.gcd g' s' ^ 2) ^ 2 :=
      pow_dvd_pow_of_dvd gcd_pow_right_dvd_pow_gcd 2
    have h1_unit : GCDMonoid.gcd g' s' = 1 := Nat.isUnit_iff.mp hunit
    rw [h1_unit] at h3
    simpa using h1.trans (h2.trans h3)
  have hg'_eq : g' = 1 := by
    have hle : g' ^ 2 ≤ 1 := Nat.le_of_dvd zero_lt_one hg'2_dvd_one
    nlinarith
  refine ⟨s', ?_⟩
  calc
    s = c * s' := hs'
    _ = (c * 1) * s' := by ring
    _ = g * s' := by rw [← hg'_eq, ← hg']

private lemma exists_gcd_sq_decomp {k₁ k₂ n : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (hn : (n : ℝ) = (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2) :
    ∃ g a b : ℕ, 1 ≤ g ∧ 1 ≤ a ∧ 1 ≤ b ∧
      k₁ = 1 + g * a ^ 2 ∧ k₂ = 1 + g * b ^ 2 ∧ n = g * (a + b) ^ 2 := by
  let x : ℕ := k₁ - 1
  let y : ℕ := k₂ - 1
  have hx : 1 ≤ x := by omega
  have hy : 1 ≤ y := by omega
  have hx_real : ((k₁ : ℝ) - 1) = (x : ℝ) := by
    dsimp only [x]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hy_real : ((k₂ : ℝ) - 1) = (y : ℝ) := by
    dsimp only [y]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hx_real, hy_real] at hn
  have hrx_sq : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt (Nat.cast_nonneg x)
  have hry_sq : Real.sqrt (y : ℝ) ^ 2 = (y : ℝ) := Real.sq_sqrt (Nat.cast_nonneg y)
  have hprod_nn : 0 ≤ Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hn_expand : (n : ℝ) = (x : ℝ) + (y : ℝ) + 2 * (Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ)) := by
    calc
      (n : ℝ) = (Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ)) ^ 2 := hn
      _ = Real.sqrt (x : ℝ) ^ 2 + Real.sqrt (y : ℝ) ^ 2 +
            2 * (Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ)) := by ring
      _ = (x : ℝ) + (y : ℝ) + 2 * (Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ)) := by
            rw [hrx_sq, hry_sq]
  have hxy_le_n : x + y ≤ n := by
    have hle_real : ((x + y : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hle_real
  let d : ℕ := n - (x + y)
  have hd_real : (d : ℝ) = 2 * (Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ)) := by
    have hcast : (d : ℝ) = (n : ℝ) - ((x + y : ℕ) : ℝ) := Nat.cast_sub hxy_le_n
    push_cast at hcast
    linarith
  have hd_sq_real : ((d ^ 2 : ℕ) : ℝ) = ((4 * (x * y) : ℕ) : ℝ) := by
    push_cast
    calc
      (d : ℝ) ^ 2 = (2 * (Real.sqrt (x : ℝ) * Real.sqrt (y : ℝ))) ^ 2 := by rw [hd_real]
      _ = 4 * (Real.sqrt (x : ℝ) ^ 2 * Real.sqrt (y : ℝ) ^ 2) := by ring
      _ = 4 * ((x : ℝ) * (y : ℝ)) := by rw [hrx_sq, hry_sq]
  have hd_sq : d ^ 2 = 4 * (x * y) := by exact_mod_cast hd_sq_real
  let s : ℕ := d / 2
  have hd_even : d = 2 * s := by
    have hdiv := Nat.div_add_mod d 2
    have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · omega
    · exfalso
      have hd_odd : d = 2 * s + 1 := by omega
      have hsq_odd : d ^ 2 = 4 * (s ^ 2 + s) + 1 := by
        rw [hd_odd]
        ring
      omega
  have hxy_sq : x * y = s ^ 2 := by
    have h4 : 4 * s ^ 2 = 4 * (x * y) := by
      calc
        4 * s ^ 2 = (2 * s) ^ 2 := by ring
        _ = d ^ 2 := by rw [← hd_even]
        _ = 4 * (x * y) := hd_sq
    omega
  obtain ⟨u, v, hxu, hyv, huv_unit⟩ := extract_gcd x y
  let g : ℕ := GCDMonoid.gcd x y
  have hg_pos : 1 ≤ g := by
    by_contra! hg0
    have hg_eq : g = 0 := by omega
    have hx0 : x = 0 := by
      change x = g * u at hxu
      rw [hg_eq, zero_mul] at hxu
      exact hxu
    omega
  have hg_dvd_s : g ∣ s := by
    refine dvd_of_sq_dvd_sq hg_pos ⟨u * v, ?_⟩
    calc
      s ^ 2 = x * y := hxy_sq.symm
      _ = (g * u) * (g * v) := by rw [← hxu, ← hyv]
      _ = g ^ 2 * (u * v) := by ring
  obtain ⟨t, ht⟩ := hg_dvd_s
  have huv_sq : u * v = t ^ 2 := by
    have hmul : g ^ 2 * (u * v) = g ^ 2 * t ^ 2 := by
      calc
        g ^ 2 * (u * v) = (g * u) * (g * v) := by ring
        _ = x * y := by rw [← hxu, ← hyv]
        _ = s ^ 2 := hxy_sq
        _ = (g * t) ^ 2 := by rw [ht]
        _ = g ^ 2 * t ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) 2) hmul
  have hvu_unit : IsUnit (GCDMonoid.gcd v u) := (gcd_comm' u v).isUnit_iff.mp huv_unit
  have hvu_sq : v * u = t ^ 2 := mul_comm u v ▸ huv_sq
  obtain ⟨a, rfl⟩ := exists_eq_pow_of_mul_eq_pow huv_unit huv_sq
  obtain ⟨b, rfl⟩ := exists_eq_pow_of_mul_eq_pow hvu_unit hvu_sq
  have ha : 1 ≤ a := by
    by_contra! ha0
    have ha_eq : a = 0 := by omega
    change x = g * a ^ 2 at hxu
    rw [ha_eq] at hxu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hxu
    omega
  have hb : 1 ≤ b := by
    by_contra! hb0
    have hb_eq : b = 0 := by omega
    change y = g * b ^ 2 at hyv
    rw [hb_eq] at hyv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hyv
    omega
  have hk₁_eq : k₁ = 1 + g * a ^ 2 := by
    change x = g * a ^ 2 at hxu
    omega
  have hk₂_eq : k₂ = 1 + g * b ^ 2 := by
    change y = g * b ^ 2 at hyv
    omega
  have hn_eq : n = g * (a + b) ^ 2 := by
    let rg : ℝ := Real.sqrt (g : ℝ)
    have hrg_nn : 0 ≤ rg := Real.sqrt_nonneg _
    have hrg_sq : rg ^ 2 = (g : ℝ) := Real.sq_sqrt (Nat.cast_nonneg g)
    have hsqrt_x : Real.sqrt (x : ℝ) = rg * (a : ℝ) := by
      have hx_cast : (x : ℝ) = (rg * (a : ℝ)) ^ 2 := by
        change x = g * a ^ 2 at hxu
        rw [hxu]
        push_cast
        rw [← hrg_sq]
        ring
      rw [hx_cast, Real.sqrt_sq (mul_nonneg hrg_nn (Nat.cast_nonneg a))]
    have hsqrt_y : Real.sqrt (y : ℝ) = rg * (b : ℝ) := by
      have hy_cast : (y : ℝ) = (rg * (b : ℝ)) ^ 2 := by
        change y = g * b ^ 2 at hyv
        rw [hyv]
        push_cast
        rw [← hrg_sq]
        ring
      rw [hy_cast, Real.sqrt_sq (mul_nonneg hrg_nn (Nat.cast_nonneg b))]
    have hn_real : (n : ℝ) = ((g * (a + b) ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc
        (n : ℝ) = (Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ)) ^ 2 := hn
        _ = (rg * (a : ℝ) + rg * (b : ℝ)) ^ 2 := by rw [hsqrt_x, hsqrt_y]
        _ = rg ^ 2 * ((a : ℝ) + (b : ℝ)) ^ 2 := by ring
        _ = (g : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 2 := by rw [hrg_sq]
    exact_mod_cast hn_real
  exact ⟨g, a, b, hg_pos, ha, hb, hk₁_eq, hk₂_eq, hn_eq⟩

/-- Whenever $k_1, k_2 \ge 2$ and $n = (\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2$ is a natural number,
there exists a $(k_1, k_2)$-enabling graph on `Fin n`. -/
theorem exists_fin_isBiEnabling_of_sq_sqrt_add_sqrt_eq {k₁ k₂ n : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (hn : (n : ℝ) = (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2) :
    ∃ G : SimpleGraph (Fin n), IsBiEnabling G k₁ k₂ := by
  obtain ⟨g, a, b, hg, ha, hb, rfl, rfl, rfl⟩ := exists_gcd_sq_decomp hk₁ hk₂ hn
  have : NeZero (a + b) := ⟨by omega⟩
  have hcard :
      Fintype.card ((ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b))) =
        g * (a + b) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  let e : Fin (g * (a + b) ^ 2) ≃
      (ZMod (a + b) × Fin (g * a)) ⊕ (ZMod (a + b) × Fin (g * b)) :=
    (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  let G' : SimpleGraph (Fin (g * (a + b) ^ 2)) := (biregularEnablingGraph g a b).comap e
  have iso : G' ≃g biregularEnablingGraph g a b :=
    { toEquiv := e
      map_rel_iff' := by simp [G'] }
  exact ⟨G', (Iso.isBiEnabling_iff iso).mpr (isBiEnabling_biregularEnablingGraph hg ha hb)⟩

end BiregularConstruction

/-! ### Main two-color theorem -/

section MainTwoColor

/-- For $k_1, k_2 \ge 2$, if $(\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2$ is an integer, then
$\mathrm{biEnablingOrder}(k_1, k_2) = (\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2$. -/
theorem biEnablingOrder_eq_of_sq_sqrt_add_sqrt_int {k₁ k₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (hint : ∃ m : ℤ, (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2 = (m : ℝ)) :
    (biEnablingOrder k₁ k₂ : ℝ) =
      (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2 := by
  obtain ⟨m, hm⟩ := hint
  have hm_nn_real : (0 : ℝ) ≤ (m : ℝ) := by
    rw [← hm]
    exact sq_nonneg _
  have hm_nn : 0 ≤ m := by exact_mod_cast hm_nn_real
  let n : ℕ := m.toNat
  have hn_cast : (n : ℝ) = (m : ℝ) := by
    have hzm : (n : ℤ) = m := Int.toNat_of_nonneg hm_nn
    exact_mod_cast hzm
  obtain ⟨G, hG⟩ := exists_fin_isBiEnabling_of_sq_sqrt_add_sqrt_eq hk₁ hk₂ (hn_cast.trans hm.symm)
  have hle_nat : biEnablingOrder k₁ k₂ ≤ n :=
    (biEnablingOrder_le_iff (by omega) (by omega)).mpr ⟨G, hG⟩
  have hle_real : (biEnablingOrder k₁ k₂ : ℝ) ≤
      (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2 := by
    have h1 : (biEnablingOrder k₁ k₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle_nat
    linarith
  exact le_antisymm hle_real (sq_sqrt_add_sqrt_le_biEnablingOrder hk₁ hk₂)

/-- For all $k_1, k_2 \ge 2$, the minimum order of a $(k_1, k_2)$-enabling graph satisfies
$(\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2 \le \mathrm{biEnablingOrder}(k_1, k_2)$, with equality
whenever $(\sqrt{k_1 - 1} + \sqrt{k_2 - 1})^2$ is an integer. -/
theorem biEnablingOrder_lower_and_eq_of_int {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) :
    (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2 ≤
      (biEnablingOrder k₁ k₂ : ℝ) ∧
    ((∃ m : ℤ, (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2 = (m : ℝ)) →
      (biEnablingOrder k₁ k₂ : ℝ) =
        (Real.sqrt ((k₁ : ℝ) - 1) + Real.sqrt ((k₂ : ℝ) - 1)) ^ 2) :=
  ⟨sq_sqrt_add_sqrt_le_biEnablingOrder hk₁ hk₂,
    biEnablingOrder_eq_of_sq_sqrt_add_sqrt_int hk₁ hk₂⟩

end MainTwoColor

/-! ### Diagonal formula, balanced $P_4$ blow-up, and the Feige–Pauzner conjecture -/

section FeigePauzner

/-- For all $k \ge 2$, the minimum order of a $k$-enabling graph is $4k - 4$. -/
theorem biEnablingOrder_diag {k : ℕ} (hk : 2 ≤ k) : biEnablingOrder k k = 4 * k - 4 := by
  have hk_real : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hsq : (Real.sqrt ((k : ℝ) - 1) + Real.sqrt ((k : ℝ) - 1)) ^ 2 = ((4 * k - 4 : ℕ) : ℝ) := by
    have hrt : Real.sqrt ((k : ℝ) - 1) ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
    rw [Nat.cast_sub (by omega)]
    push_cast
    calc
      (Real.sqrt ((k : ℝ) - 1) + Real.sqrt ((k : ℝ) - 1)) ^ 2
          = 4 * Real.sqrt ((k : ℝ) - 1) ^ 2 := by ring
      _ = 4 * (k : ℝ) - 4 := by linarith
  have heq := biEnablingOrder_eq_of_sq_sqrt_add_sqrt_int hk hk ⟨(4 * k - 4 : ℕ), by simpa using hsq⟩
  rw [hsq] at heq
  exact_mod_cast heq

/-- Feige and Pauzner's balanced $P_4$ blow-up on `Fin n`, partitioning vertices according to
`x.val % 4` into four parts $V_0, V_1, V_2, V_3$ where $V_1$ and $V_2$ induce cliques and all
edges between $(V_0, V_1)$, $(V_1, V_2)$, and $(V_2, V_3)$ are present. -/
def p4BlowupGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y :=
    x ≠ y ∧
      ((x.val % 4 = 1 ∧ y.val % 4 = 1) ∨
       (x.val % 4 = 2 ∧ y.val % 4 = 2) ∨
       (x.val % 4 = 0 ∧ y.val % 4 = 1) ∨ (x.val % 4 = 1 ∧ y.val % 4 = 0) ∨
       (x.val % 4 = 1 ∧ y.val % 4 = 2) ∨ (x.val % 4 = 2 ∧ y.val % 4 = 1) ∨
       (x.val % 4 = 2 ∧ y.val % 4 = 3) ∨ (x.val % 4 = 3 ∧ y.val % 4 = 2))
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Papers.arxiv_2604_20962.p4BlowupGraph`. -/
theorem p4BlowupGraph_def (n : ℕ) :
    p4BlowupGraph n =
      { Adj := fun x y ↦
          x ≠ y ∧
            ((x.val % 4 = 1 ∧ y.val % 4 = 1) ∨
             (x.val % 4 = 2 ∧ y.val % 4 = 2) ∨
             (x.val % 4 = 0 ∧ y.val % 4 = 1) ∨ (x.val % 4 = 1 ∧ y.val % 4 = 0) ∨
             (x.val % 4 = 1 ∧ y.val % 4 = 2) ∨ (x.val % 4 = 2 ∧ y.val % 4 = 1) ∨
             (x.val % 4 = 2 ∧ y.val % 4 = 3) ∨ (x.val % 4 = 3 ∧ y.val % 4 = 2))
        symm := ⟨by
          intro x y h
          exact ⟨h.1.symm, by omega⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp, grind =]
theorem p4BlowupGraph_adj (n : ℕ) (x y : Fin n) :
    (p4BlowupGraph n).Adj x y ↔
      x ≠ y ∧
        ((x.val % 4 = 1 ∧ y.val % 4 = 1) ∨
         (x.val % 4 = 2 ∧ y.val % 4 = 2) ∨
         (x.val % 4 = 0 ∧ y.val % 4 = 1) ∨ (x.val % 4 = 1 ∧ y.val % 4 = 0) ∨
         (x.val % 4 = 1 ∧ y.val % 4 = 2) ∨ (x.val % 4 = 2 ∧ y.val % 4 = 1) ∨
         (x.val % 4 = 2 ∧ y.val % 4 = 3) ∨ (x.val % 4 = 3 ∧ y.val % 4 = 2)) :=
  Iff.rfl

private lemma card_mod_four_part_ge {n c : ℕ} (hc : c < 4) :
    n / 4 ≤ #(Finset.univ.filter (fun x : Fin n ↦ x.val % 4 = c)) := by
  let emb : Fin (n / 4) ↪ Fin n :=
    ⟨fun j ↦ ⟨4 * j.val + c, by omega⟩, fun j₁ j₂ h ↦ by
      apply Fin.ext
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega⟩
  have hsub : Finset.univ.map emb ⊆ Finset.univ.filter (fun x : Fin n ↦ x.val % 4 = c) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, -, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (4 * j.val + c) % 4 = c
    omega
  simpa using Finset.card_le_card hsub

/-- For every $n > 0$, the balanced $P_4$ blow-up `p4BlowupGraph n` is
$(\lfloor n / 4 \rfloor + 1)$-enabling. -/
theorem isEnabling_p4BlowupGraph {n : ℕ} (hn : 0 < n) :
    IsEnabling (p4BlowupGraph n) (n / 4 + 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  by_cases hn4 : n < 4
  · have hdiv : n / 4 + 1 = 1 := by omega
    rw [hdiv]
    exact isEnabling_one (p4BlowupGraph n)
  · have hq : 1 ≤ n / 4 := by omega
    let part (c : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x.val % 4 = c)
    have hcard0 : n / 4 ≤ #(part 0) := card_mod_four_part_ge (by decide)
    have hcard1 : n / 4 ≤ #(part 1) := card_mod_four_part_ge (by decide)
    have hcard2 : n / 4 ≤ #(part 2) := card_mod_four_part_ge (by decide)
    have hcard3 : n / 4 ≤ #(part 3) := card_mod_four_part_ge (by decide)
    have hdisj12 : Disjoint (part 1) (part 2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [part, Finset.mem_filter] at hx1 hx2
      omega
    have hdisj03 : Disjoint (part 0) (part 3) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx3
      simp only [part, Finset.mem_filter] at hx0 hx3
      omega
    let K12 : Finset (Fin n) := part 1 ∪ part 2
    let I03 : Finset (Fin n) := part 0 ∪ part 3
    have hcliq12 : (p4BlowupGraph n).IsClique K12 := by
      intro x hx y hy hxy
      simp only [K12, part, Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx hy
      rw [p4BlowupGraph_adj]
      exact ⟨hxy, by omega⟩
    have hindep03 : (p4BlowupGraph n).IsIndepSet I03 := by
      intro x hx y hy _
      simp only [I03, part, Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx hy
      rw [p4BlowupGraph_adj]
      omega
    have hcard12 : n / 4 + 1 ≤ #K12 := by
      dsimp only [K12]
      rw [Finset.card_union_of_disjoint hdisj12]
      omega
    have hcard03 : n / 4 + 1 ≤ #I03 := by
      dsimp only [I03]
      rw [Finset.card_union_of_disjoint hdisj03]
      omega
    rw [isEnabling_iff_of_nonempty]
    intro v
    have hmod : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
    rcases hmod with hv0 | hv1 | hv2 | hv3
    · refine ⟨?_, ?_⟩
      · have hv_not : v ∉ part 1 := by simp [part, hv0]
        let K : Finset (Fin n) := insert v (part 1)
        have hK : (p4BlowupGraph n).IsClique K := by
          intro x hx y hy hxy
          simp only [K, part, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx hy
          rw [p4BlowupGraph_adj]
          refine ⟨hxy, ?_⟩
          rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> omega
        refine exists_isNClique_of_isClique_le (K := K) (Finset.mem_insert_self v _) hK
          (by omega) ?_
        dsimp only [K]
        rw [Finset.card_insert_of_notMem hv_not]
        omega
      · have hv_mem : v ∈ I03 :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩)
        exact exists_isNIndepSet_of_isIndepSet_le hv_mem hindep03 (by omega) hcard03
    · refine ⟨?_, ?_⟩
      · have hv_mem : v ∈ K12 :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1⟩)
        exact exists_isNClique_of_isClique_le hv_mem hcliq12 (by omega) hcard12
      · have hv_not : v ∉ part 3 := by simp [part, hv1]
        let I : Finset (Fin n) := insert v (part 3)
        have hI : (p4BlowupGraph n).IsIndepSet I := by
          intro x hx y hy _
          simp only [I, part, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx hy
          rw [p4BlowupGraph_adj]
          rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> omega
        refine exists_isNIndepSet_of_isIndepSet_le (K := I) (Finset.mem_insert_self v _) hI
          (by omega) ?_
        dsimp only [I]
        rw [Finset.card_insert_of_notMem hv_not]
        omega
    · refine ⟨?_, ?_⟩
      · have hv_mem : v ∈ K12 :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
        exact exists_isNClique_of_isClique_le hv_mem hcliq12 (by omega) hcard12
      · have hv_not : v ∉ part 0 := by simp [part, hv2]
        let I : Finset (Fin n) := insert v (part 0)
        have hI : (p4BlowupGraph n).IsIndepSet I := by
          intro x hx y hy _
          simp only [I, part, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx hy
          rw [p4BlowupGraph_adj]
          rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> omega
        refine exists_isNIndepSet_of_isIndepSet_le (K := I) (Finset.mem_insert_self v _) hI
          (by omega) ?_
        dsimp only [I]
        rw [Finset.card_insert_of_notMem hv_not]
        omega
    · refine ⟨?_, ?_⟩
      · have hv_not : v ∉ part 2 := by simp [part, hv3]
        let K : Finset (Fin n) := insert v (part 2)
        have hK : (p4BlowupGraph n).IsClique K := by
          intro x hx y hy hxy
          simp only [K, part, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx hy
          rw [p4BlowupGraph_adj]
          refine ⟨hxy, ?_⟩
          rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> omega
        refine exists_isNClique_of_isClique_le (K := K) (Finset.mem_insert_self v _) hK
          (by omega) ?_
        dsimp only [K]
        rw [Finset.card_insert_of_notMem hv_not]
        omega
      · have hv_mem : v ∈ I03 :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
        exact exists_isNIndepSet_of_isIndepSet_le hv_mem hindep03 (by omega) hcard03

/-- For every positive graph order $n > 0$, the maximum $k$ for which an $n$-vertex $k$-enabling
graph exists is $\lfloor n / 4 \rfloor + 1$ (resolving the Feige–Pauzner conjecture). -/
theorem maxEnablingSize_eq_div_four_add_one {n : ℕ} (hn : 0 < n) :
    maxEnablingSize n = n / 4 + 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxEnablingSize_le_iff hn]
    intro G hG
    have hle : biEnablingOrder (n / 4 + 2) (n / 4 + 2) ≤ Fintype.card (Fin n) :=
      (isEnabling_iff.mp hG).biEnablingOrder_le_card
    rw [biEnablingOrder_diag (by omega), Fintype.card_fin] at hle
    omega
  · exact (le_maxEnablingSize_iff hn (by omega)).mpr ⟨p4BlowupGraph n, isEnabling_p4BlowupGraph hn⟩

/-- Concrete evaluation $\mathrm{biEnablingOrder}(3, 9) = 18$, corresponding to the extremal
$(4, 2)$-biregular construction on $6 + 12 = 18$ vertices. -/
theorem biEnablingOrder_three_nine : biEnablingOrder 3 9 = 18 := by
  have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have h8 : (8 : ℝ) = (2 * Real.sqrt 2) ^ 2 := by
      calc
        (8 : ℝ) = 4 * 2 := by norm_num
        _ = 4 * Real.sqrt 2 ^ 2 := by rw [hsq2]
        _ = (2 * Real.sqrt 2) ^ 2 := by ring
    rw [h8, Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2))]
  have hval :
      (Real.sqrt (((3 : ℕ) : ℝ) - 1) + Real.sqrt (((9 : ℕ) : ℝ) - 1)) ^ 2 = ((18 : ℕ) : ℝ) := by
    have h3 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
    have h9 : ((9 : ℕ) : ℝ) - 1 = 8 := by norm_num
    rw [h3, h9, hsqrt8]
    push_cast
    calc
      (Real.sqrt 2 + 2 * Real.sqrt 2) ^ 2 = 9 * Real.sqrt 2 ^ 2 := by ring
      _ = 18 := by rw [hsq2]; norm_num
  have heq := biEnablingOrder_eq_of_sq_sqrt_add_sqrt_int (k₁ := 3) (k₂ := 9) (by decide) (by decide)
    ⟨18, by simpa using hval⟩
  rw [hval] at heq
  exact_mod_cast heq

end FeigePauzner

end Papers.arxiv_2604_20962

end
