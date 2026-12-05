module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07546.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_07546.SingleAmalgamation

/-!
# Necessary and Sufficient Embedding Condition for Unit Incidence (`b = 1`)

This module formalizes the unit-incidence (`b = 1`) embedding characterization for equitable
`(2t + 1, 2t)`-edge-colorings of `K_{2t + 1}`, together with an explicit `K_5 → K_7` modular
counterexample (`t₁ = 2`, `t₂ = 3`, `b = 1`) refuting the transposed `t₁ ≤ 2 * t₂` inequality in
the compiled source.

The counterexample `counterexample_b_eq_one_literal_bound`, the necessity bound `2 * t₁ ≤ t₂`, and
the boundary `t₂ = 2 * t₁` Kőnig–modular construction, as well as the strict `2 * t₁ < t₂`
sufficiency case via `Graph.bahmanianRodger_detachment` and `exists_extending_of_amalg`, are all
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.07546».colorIncidence_mk_fin`: finite filter-cardinality formula for
  `colorIncidence` of an explicit `SimpleGraph.EdgeLabeling.mk` on `Fin n`.
- `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_of_colorIncidence_le_one`: any edge
  labeling of `K_{2t + 1}` (`t ≥ 1`) in `Fin (2t + 1)` with monochromatic degrees at most `1` is
  an equitable `(2t + 1, 2t)`-edge-coloring.
- `Papers.«arxiv-2610.07546».k5ModColoring`, `Papers.«arxiv-2610.07546».k5ModColoring_get`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_k5ModColoring`,
  `Papers.«arxiv-2610.07546».not_canEmbedTopEquitable_k5ModColoring`,
  `Papers.«arxiv-2610.07546».counterexample_b_eq_one_literal_bound`: explicit modular equitable
  `(5, 4)`-edge-coloring of `K_5` that cannot embed into any equitable `(7, 6)`-edge-coloring of
  `K_7`, proved under standard Lean axioms.
- `Papers.«arxiv-2610.07546».canEmbed_iff_of_b_eq_one`: when `b = 1` and `1 ≤ t₁ < t₂`, an
  equitable `(2t₁ + 1, 2t₁)`-edge-coloring of `K_{2t₁ + 1}` embeds into an equitable
  `(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂ + 1}` if and only if `2 * t₁ ≤ t₂`.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Section 3 (`L411–421`), specifically
Lemma `\label{thm:b(n)=1}` (`L414–418`).
-/

public section

namespace Papers.arxiv_2610_07546

open scoped Graph Sym2

/-! ### Unit-incidence builders and necessity -/

/-- Filter-cardinality formula for `colorIncidence` of an explicit symmetric edge-labeling on
`Fin n` with palette `Fin s`. -/
theorem colorIncidence_mk_fin {n s : ℕ} (f : Fin n → Fin n → Fin s)
    (hsymm : ∀ u v, f v u = f u v) (u : Fin n) (c : Fin s) :
    colorIncidence (G := (⊤ : SimpleGraph (Fin n)))
      (SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ f x y) (fun x y _ ↦ hsymm x y)) u c =
      ((Finset.univ : Finset (Fin n)).filter fun v ↦ u ≠ v ∧ f u v = c).card := by
  let W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s) :=
    SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ f x y) (fun x y _ ↦ hsymm x y)
  have hset : (W.labelGraph c).neighborSet u =
      (((Finset.univ : Finset (Fin n)).filter fun v ↦ u ≠ v ∧ f u v = c) : Set (Fin n)) := by
    ext v
    simp [SimpleGraph.mem_neighborSet, W, SimpleGraph.EdgeLabeling.get_mk]
  rw [colorIncidence_def, hset, Set.ncard_coe_finset]

/-- Any edge-labeling `W` of `K_{2t + 1}` (`1 ≤ t`) with palette `Fin (2t + 1)` in which every
color has incidence at most `1` at every vertex is an equitable `(2t + 1, 2t)`-edge-coloring. -/
theorem isEquitableSPEdgeColoring_of_colorIncidence_le_one {t : ℕ} (ht : 1 ≤ t)
    (W : SimpleGraph.TopEdgeLabeling (Fin (2 * t + 1)) (Fin (2 * t + 1)))
    (hle : ∀ u k, colorIncidence W u k ≤ 1) :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin (2 * t + 1))) (2 * t + 1) (2 * t) W := by
  refine isEquitableSPEdgeColoring_top_of_missing_one_const ht le_rfl ⟨0, rfl⟩
    (by simp) (by simp) W fun u ↦ ?_
  have hsum : ∑ i : Fin (2 * t + 1), colorIncidence W u i = 2 * t := by
    have hdeg := (sum_colorIncidence_eq_degree W u).trans (SimpleGraph.IsRegularOfDegree.top u)
    simpa using hdeg
  have hex_zero : ∃ c₀ : Fin (2 * t + 1), colorIncidence W u c₀ = 0 := by
    by_contra! hpos
    have hge : ∑ _i : Fin (2 * t + 1), 1 ≤ ∑ i : Fin (2 * t + 1), colorIncidence W u i :=
      Finset.sum_le_sum fun i _ ↦ Nat.pos_of_ne_zero (hpos i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      hsum] at hge
    omega
  obtain ⟨c₀, hc₀⟩ := hex_zero
  refine ⟨c₀, hc₀, fun i hi ↦ ?_⟩
  by_contra hne1
  have hi0 : colorIncidence W u i = 0 := by have := hle u i; omega
  have hc₀_mem : c₀ ∈ (Finset.univ : Finset (Fin (2 * t + 1))) := Finset.mem_univ c₀
  have hi_mem : i ∈ (Finset.univ : Finset (Fin (2 * t + 1))).erase c₀ :=
    Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  have hsplit₁ := (Finset.add_sum_erase Finset.univ (fun k ↦ colorIncidence W u k) hc₀_mem).symm
  have hsplit₂ := (Finset.add_sum_erase (Finset.univ.erase c₀)
    (fun k ↦ colorIncidence W u k) hi_mem).symm
  have hrest_le : ∑ k ∈ (Finset.univ.erase c₀).erase i, colorIncidence W u k ≤
      ((Finset.univ.erase c₀).erase i).card := by
    simpa using Finset.sum_le_sum fun k _ ↦ hle u k
  have hcard : ((Finset.univ.erase c₀).erase i).card = 2 * t - 1 := by
    rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem hc₀_mem, Finset.card_univ,
      Fintype.card_fin]
    omega
  omega

private lemma missingColorOf_bijective_of_b_eq_one {t : ℕ} (ht : 1 ≤ t)
    {W : SimpleGraph.TopEdgeLabeling (Fin (2 * t + 1)) (Fin (2 * t + 1))}
    (hW : IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin (2 * t + 1))) (2 * t + 1) (2 * t) W) :
    Function.Bijective (missingColorOf hW) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun c ↦ ?_, rfl⟩
  obtain ⟨_, hpos⟩ := odd_ncard_missing_and_pos ht le_rfl ⟨0, rfl⟩ (by simp) hW c
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
    (by omega : {u : Fin (2 * t + 1) | IsMissingColor W u c}.ncard ≠ 0)
  exact ⟨u, (eq_missingColorOf_of_isMissingColor hW hu).symm⟩

private lemma two_mul_le_of_canEmbed_b_eq_one {t₁ t₂ : ℕ} (_ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ + 1)) (Fin (2 * t₁ + 1))}
    (_hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁)
    (hEmb : CanEmbedTopEquitable (2 * t₂ + 1) (2 * t₂ + 1) (2 * t₂) W₁) :
    2 * t₁ ≤ t₂ := by
  classical
  have hn : 2 * t₁ + 1 < 2 * t₂ + 1 := by omega
  obtain ⟨W₂, hW₂, hext⟩ := (canEmbedTopEquitable_iff_exists_extending hn hn.le W₁).mp hEmb
  have hbij := missingColorOf_bijective_of_b_eq_one (by omega) hW₂
  let c₀ : Fin (2 * t₂ + 1) := ⟨2 * t₁ + 1, hn⟩
  obtain ⟨u₀, hu₀⟩ := hbij.2 c₀
  let VO : Finset (Fin (2 * t₂ + 1)) := Finset.univ.map (Fin.castLEEmb hn.le)
  let VN : Finset (Fin (2 * t₂ + 1)) := VOᶜ
  have hmem_VO : ∀ u : Fin (2 * t₂ + 1), u ∈ VO ↔ u.1 < 2 * t₁ + 1 := by
    intro u
    simp only [VO, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun h ↦ ⟨⟨u.1, h⟩, Fin.ext rfl⟩⟩
  have hex_nb : ∀ u ∈ VO.erase u₀,
      ∃ v : Fin (2 * t₂ + 1), ∃ huv : u ≠ v, W₂.get u v huv = c₀ := by
    intro u hu
    have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
    have hmc : c₀ ≠ missingColorOf hW₂ u := fun h ↦ hne (hbij.1 (h.symm.trans hu₀.symm))
    obtain ⟨v, huv, hcol⟩ := (mem_incidentColorSet_iff_ne_missingColorOf hW₂ u c₀).mpr hmc
    exact ⟨v, huv, hcol⟩
  let f : Fin (2 * t₂ + 1) → Fin (2 * t₂ + 1) :=
    fun u ↦ if hu : u ∈ VO.erase u₀ then (hex_nb u hu).choose else u₀
  have hf_spec : ∀ u (hu : u ∈ VO.erase u₀),
      ∃ huv : u ≠ f u, W₂.get u (f u) huv = c₀ := by
    intro u hu
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    exact (hex_nb u hu).choose_spec
  have hf_maps : ∀ u ∈ VO.erase u₀, f u ∈ VN.erase u₀ := by
    intro u hu
    obtain ⟨huv, hcol⟩ := hf_spec u hu
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hfu₀
      have hsymm : W₂.get (f u) u huv.symm = c₀ :=
        (W₂.get_comm u (f u) huv.symm).trans hcol
      have hget : W₂.get u₀ u (hfu₀ ▸ huv.symm) = c₀ := by
        simpa [SimpleGraph.EdgeLabeling.get_eq, hfu₀] using hsymm
      exact get_ne_missingColorOf hW₂ (hfu₀ ▸ huv.symm) (hget.trans hu₀.symm)
    · rw [Finset.mem_compl, hmem_VO]
      intro hlt_fu
      have hlt_u : u.1 < 2 * t₁ + 1 := (hmem_VO u).mp (Finset.mem_of_mem_erase hu)
      let i : Fin (2 * t₁ + 1) := ⟨u.1, hlt_u⟩
      let j : Fin (2 * t₁ + 1) := ⟨(f u).1, hlt_fu⟩
      have hij : i ≠ j := fun h ↦ huv (Fin.ext (by simpa [i, j] using congrArg Fin.val h))
      have heq := hext i j hij
      have hget_eq : W₂.get (Fin.castLE hn.le i) (Fin.castLE hn.le j)
          (by simpa using hij) = W₂.get u (f u) huv := by
        simp [SimpleGraph.EdgeLabeling.get_eq, i, j]
      rw [hget_eq, hcol] at heq
      have hval := congrArg Fin.val heq
      simp only [c₀, Fin.val_castLE] at hval
      exact absurd (W₁.get i j hij).2 (by omega)
  have hf_inj : Set.InjOn f (VO.erase u₀ : Set (Fin (2 * t₂ + 1))) := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    obtain ⟨h₁, hc₁⟩ := hf_spec u₁ hu₁
    obtain ⟨h₂, hc₂⟩ := hf_spec u₂ hu₂
    let v := f u₁
    have hv₁ : u₁ ∈ (W₂.labelGraph c₀).neighborSet v :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj v u₁).mpr
        ⟨h₁.symm, (W₂.get_comm u₁ v h₁.symm).trans hc₁⟩
    have hv₂ : u₂ ∈ (W₂.labelGraph c₀).neighborSet v := by
      have h₂' : v ≠ u₂ := fun hvu₂ ↦ h₂ (hvu₂.symm.trans heq)
      have hc₂' : W₂.get v u₂ h₂' = c₀ := by
        have hsymm := (W₂.get_comm u₂ (f u₂) h₂.symm).trans hc₂
        simpa [SimpleGraph.EdgeLabeling.get_eq, v, heq] using hsymm
      exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj v u₂).mpr ⟨h₂', hc₂'⟩
    have hsub : ({u₁, u₂} : Set (Fin (2 * t₂ + 1))) ⊆ (W₂.labelGraph c₀).neighborSet v := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hzu₂
      · exact hv₁
      · exact Set.mem_singleton_iff.mp hzu₂ ▸ hv₂
    have hle_ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hne, ← colorIncidence_def] at hle_ncard
    have hinc_v : c₀ ∈ W₂.incidentColorSet v :=
      ⟨u₁, h₁.symm, (W₂.get_comm u₁ v h₁.symm).trans hc₁⟩
    have hcard₁ : colorIncidence W₂ v c₀ = 1 :=
      colorIncidence_eq_b_of_isEquitableSPEdgeColoring (t := t₂) (b := 1)
        (by simp) hW₂ v hinc_v
    omega
  have hcard_le : (VO.erase u₀).card ≤ (VN.erase u₀).card :=
    Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hVO_card : VO.card = 2 * t₁ + 1 := by simp [VO]
  have hVN_card : VN.card = (2 * t₂ + 1) - (2 * t₁ + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hVO_card]
  have hlo : VO.card - 1 ≤ (VO.erase u₀).card := Finset.pred_card_le_card_erase
  have hhi : (VN.erase u₀).card ≤ VN.card := Finset.card_erase_le
  omega

/-! ### Counterexample for the literal `b = 1` bound -/

private def k5ModFun (u v : Fin 5) : Fin 5 :=
  ⟨(u.1 + v.1) % 5, Nat.mod_lt _ (by omega)⟩

private lemma k5ModFun_symm : ∀ u v : Fin 5, k5ModFun v u = k5ModFun u v := by
  decide

/-- Explicit modular `(5, 4)`-edge-coloring of `K_5` assigning edge `{u, v}` the residue
`(u + v) mod 5`. -/
def k5ModColoring : SimpleGraph.TopEdgeLabeling (Fin 5) (Fin 5) :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ k5ModFun u v) (fun u v _ ↦ k5ModFun_symm u v)

/-- Pointwise edge-color formula for `k5ModColoring`. -/
@[simp]
theorem k5ModColoring_get (u v : Fin 5) (huv : u ≠ v) :
    k5ModColoring.get u v huv = ⟨(u.1 + v.1) % 5, Nat.mod_lt _ (by omega)⟩ := by
  change (SimpleGraph.EdgeLabeling.mk _ _).get u v huv = _
  rw [SimpleGraph.EdgeLabeling.get_mk]
  rfl

/-- `k5ModColoring` is an equitable `(5, 4)`-edge-coloring of `K_5`. -/
theorem isEquitableSPEdgeColoring_k5ModColoring :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin 5)) 5 4 k5ModColoring := by
  have hle : ∀ (u : Fin 5) (k : Fin 5),
      ((Finset.univ : Finset (Fin 5)).filter fun v ↦ u ≠ v ∧ k5ModFun u v = k).card ≤ 1 := by
    decide
  exact isEquitableSPEdgeColoring_of_colorIncidence_le_one (t := 2) (by omega) k5ModColoring
    fun u k ↦ (colorIncidence_mk_fin k5ModFun k5ModFun_symm u k).le.trans (hle u k)

/-- `k5ModColoring` cannot be embedded into any equitable `(7, 6)`-edge-coloring of `K_7`. -/
theorem not_canEmbedTopEquitable_k5ModColoring :
    ¬ CanEmbedTopEquitable 7 7 6 k5ModColoring := by
  intro hEmb
  have hle := two_mul_le_of_canEmbed_b_eq_one (t₁ := 2) (t₂ := 3) (by omega) (by omega)
    isEquitableSPEdgeColoring_k5ModColoring hEmb
  omega

/-- Genuine counterexample (`t₁ = 2`, `t₂ = 3`, `b = 1`, `K_5 → K_7`) under standard Lean axioms
showing that `t₁ ≤ 2 * t₂` does not suffice for `b = 1` equitable `(2t + 1, 2t)`-embedding. -/
theorem counterexample_b_eq_one_literal_bound :
    ∃ (t₁ t₂ : ℕ) (W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ + 1)) (Fin (2 * t₁ + 1))),
      1 ≤ t₁ ∧ t₁ < t₂ ∧ t₁ ≤ 2 * t₂ ∧
        IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁ ∧
        ¬ CanEmbedTopEquitable (2 * t₂ + 1) (2 * t₂ + 1) (2 * t₂) W₁ :=
  ⟨2, 3, k5ModColoring, by omega, by omega, by omega,
    isEquitableSPEdgeColoring_k5ModColoring, not_canEmbedTopEquitable_k5ModColoring⟩

/-! ### Sufficiency for `b = 1` (`2 * t₁ < t₂` and `t₂ = 2 * t₁`) -/

private lemma canEmbed_of_two_mul_lt_b_eq_one {t₁ t₂ : ℕ} (_ht₁ : 1 ≤ t₁) (hlt : 2 * t₁ < t₂)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    CanEmbedTopEquitable (2 * t₂ + 1) (2 * t₂ + 1) (2 * t₂) W₁ := by
  classical
  let n₁ := 2 * t₁ + 1
  let n₂ := 2 * t₂ + 1
  have hn : n₁ + 2 ≤ n₂ := by dsimp [n₁, n₂]; omega
  have hs : n₁ ≤ n₂ := by dsimp [n₁, n₂]; omega
  let crossMul : Fin n₁ → Fin n₂ → ℕ := fun _ k ↦ if n₁ ≤ k.1 then 1 else 0
  let loopMul : Fin n₂ → ℕ := fun k ↦ if n₁ ≤ k.1 then t₂ - 2 * t₁ - 1 else t₂ - t₁
  let CN : Finset (Fin n₂) := Finset.univ.filter fun k ↦ n₁ ≤ k.1
  let CO : Finset (Fin n₂) := Finset.univ.filter fun k ↦ ¬ n₁ ≤ k.1
  have hCO_eq : CO = Finset.univ.map (Fin.castLEEmb hs) := by
    ext k
    simp only [CO, Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  have hCO_card : CO.card = n₁ := by simp [hCO_eq]
  have hCN_card : CN.card = n₂ - n₁ := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n₂)))
      (fun k : Fin n₂ ↦ n₁ ≤ k.1)
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    change CN.card + CO.card = n₂ at hadd
    omega
  have hcross : ∀ x : Fin n₁, ∑ k : Fin n₂, crossMul x k = n₂ - n₁ := by
    intro _
    simp only [crossMul, Finset.sum_boole, Nat.cast_id]
    exact hCN_card
  have hloops : ∑ k : Fin n₂, loopMul k = (n₂ - n₁).choose 2 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n₂)))
      (p := fun k : Fin n₂ ↦ n₁ ≤ k.1) (f := loopMul)).symm
    have h1 : ∑ k ∈ CN, loopMul k = CN.card * (t₂ - 2 * t₁ - 1) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [loopMul, (Finset.mem_filter.mp hk).2]
    have h2 : ∑ k ∈ CO, loopMul k = CO.card * (t₂ - t₁) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [loopMul, (Finset.mem_filter.mp hk).2]
    have hm_eq : n₂ - n₁ = 2 * (t₂ - t₁) := by dsimp [n₁, n₂]; omega
    rw [hsplit]
    change ∑ k ∈ CN, loopMul k + ∑ k ∈ CO, loopMul k = (n₂ - n₁).choose 2
    rw [h1, h2, hCN_card, hCO_card, hm_eq, choose_two_two_mul]
    have hb : 2 * (t₂ - t₁) - 1 = 2 * (t₂ - 2 * t₁ - 1) + (2 * t₁ + 1) := by omega
    change 2 * (t₂ - t₁) * (t₂ - 2 * t₁ - 1) + (2 * t₁ + 1) * (t₂ - t₁) =
      (t₂ - t₁) * (2 * (t₂ - t₁) - 1)
    rw [hb]
    ring
  obtain ⟨W₂, hdeg, hext⟩ := exists_extending_of_amalg hn hs W₁ crossMul loopMul hcross hloops
  refine (canEmbedTopEquitable_iff_exists_extending (by omega) hs W₁).mpr
    ⟨W₂, ?_, hext⟩
  refine isEquitableSPEdgeColoring_of_colorIncidence_le_one (by omega) W₂ fun u k ↦ ?_
  have happ := hdeg u k
  cases hφ : amalgPhi (n₁ := n₁) (n₂ := n₂) u with
  | inl x =>
    rw [hφ, amalgEta_inl, degree_amalgGraph_color_inl] at happ
    refine Graph.approxDiv_le_one Nat.one_pos ?_ happ
    split_ifs with hk
    · have hinc_le : colorIncidence W₁ x ⟨k.1, hk⟩ ≤ 1 := by
        rw [colorIncidence_eq_ite_isMissingColor (t := t₁) (b := 1) (by simp) hW₁]
        split_ifs <;> omega
      simp only [crossMul, not_le.mpr hk, ↓reduceIte, add_zero]
      exact hinc_le
    · simp [crossMul, not_lt.mp hk]
  | inr v =>
    cases v
    rw [hφ, amalgEta_inr, degree_amalgGraph_color_inr] at happ
    refine Graph.approxDiv_le_one (by dsimp [n₁, n₂]; omega) ?_ happ
    by_cases hk : n₁ ≤ k.1
    · have hsum_x : ∑ x : Fin n₁, crossMul x k = n₁ := by simp [crossMul, hk]
      rw [hsum_x]
      simp only [loopMul, hk, ↓reduceIte]
      dsimp [n₁, n₂]; omega
    · have hsum_x : ∑ x : Fin n₁, crossMul x k = 0 := by simp [crossMul, hk]
      rw [hsum_x]
      simp only [loopMul, hk, ↓reduceIte, zero_add]
      dsimp [n₁, n₂]; omega

private def modMid (t : ℕ) (a b : Fin (2 * t + 1)) : Fin (2 * t + 1) :=
  ⟨((t + 1) * (a.1 + b.1)) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩

private lemma modMid_symm (t : ℕ) (a b : Fin (2 * t + 1)) :
    modMid t b a = modMid t a b := by
  simp [modMid, add_comm]

private lemma two_mul_modMid_modEq (t : ℕ) (a b : Fin (2 * t + 1)) :
    2 * (modMid t a b).1 ≡ a.1 + b.1 [MOD 2 * t + 1] := by
  have hmod : (modMid t a b).1 ≡ (t + 1) * (a.1 + b.1) [MOD 2 * t + 1] :=
    Nat.mod_modEq _ _
  have hmul := hmod.mul_left 2
  have hrew : 2 * ((t + 1) * (a.1 + b.1)) = (a.1 + b.1) + (2 * t + 1) * (a.1 + b.1) := by ring
  rw [hrew] at hmul
  exact hmul.trans (Nat.modEq_iff_dvd.mpr ⟨-(a.1 + b.1 : ℤ), by push_cast; ring⟩)

private lemma modMid_ne_left {t : ℕ} {a b : Fin (2 * t + 1)} (hab : a ≠ b) :
    modMid t a b ≠ a := by
  intro heq
  have hm := two_mul_modMid_modEq t a b
  have hval : (modMid t a b).1 = a.1 := congrArg Fin.val heq
  have hm' : a.1 + a.1 ≡ a.1 + b.1 [MOD 2 * t + 1] := (two_mul a.1) ▸ (hval ▸ hm)
  have hcancel := Nat.ModEq.add_left_cancel' a.1 hm'.symm
  rw [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hcancel
  exact hab (Fin.ext hcancel.symm)

private lemma modMid_right_inj (t : ℕ) (a : Fin (2 * t + 1)) {b₁ b₂ : Fin (2 * t + 1)}
    (heq : modMid t a b₁ = modMid t a b₂) : b₁ = b₂ := by
  have hm₁ := two_mul_modMid_modEq t a b₁
  have hm₂ := two_mul_modMid_modEq t a b₂
  have hm₁' : 2 * (modMid t a b₂).1 ≡ a.1 + b₁.1 [MOD 2 * t + 1] := heq ▸ hm₁
  have hcancel := Nat.ModEq.add_left_cancel' a.1 (hm₁'.symm.trans hm₂)
  rw [Nat.ModEq, Nat.mod_eq_of_lt b₁.2, Nat.mod_eq_of_lt b₂.2] at hcancel
  exact Fin.ext hcancel

private lemma canEmbed_of_eq_two_mul_b_eq_one {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : t₂ = 2 * t₁)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    CanEmbedTopEquitable (2 * t₂ + 1) (2 * t₂ + 1) (2 * t₂) W₁ := by
  classical
  subst ht₂
  let n₁ := 2 * t₁ + 1
  let m := 2 * t₁
  let n₂ := 2 * (2 * t₁) + 1
  have hn : n₁ < n₂ := by dsimp [n₁, n₂]; omega
  have hs : n₁ ≤ n₂ := hn.le
  let μ := missingColorOf hW₁
  have hbij : Function.Bijective μ := missingColorOf_bijective_of_b_eq_one ht₁ hW₁
  let crossColorCode (a b : ℕ) : ℕ := ((a + n₁ - b) % n₁) - 1
  have hcode_lt : ∀ {a b : ℕ}, a < n₁ → b < n₁ → a ≠ b →
      1 ≤ (a + n₁ - b) % n₁ ∧ (a + n₁ - b) % n₁ < n₁ := by
    intro a b ha hb hab
    by_cases hba : b ≤ a
    · have hrew : a + n₁ - b = n₁ + (a - b) := by omega
      rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hcode_inj_right : ∀ {a b₁ b₂ : ℕ}, a < n₁ → b₁ < n₁ → b₂ < n₁ →
      a ≠ b₁ → a ≠ b₂ → crossColorCode a b₁ = crossColorCode a b₂ → b₁ = b₂ := by
    intro a b₁ b₂ ha hb₁ hb₂ hab₁ hab₂ heq
    have h1 := (hcode_lt ha hb₁ hab₁).1
    have h2 := (hcode_lt ha hb₂ hab₂).1
    have hmod : (a + n₁ - b₁) % n₁ = (a + n₁ - b₂) % n₁ := by
      dsimp only [crossColorCode] at heq; omega
    by_cases hba₁ : b₁ ≤ a <;> by_cases hba₂ : b₂ ≤ a
    · rw [show a + n₁ - b₁ = n₁ + (a - b₁) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), show a + n₁ - b₂ = n₁ + (a - b₂) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [show a + n₁ - b₁ = n₁ + (a - b₁) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_of_lt (by omega), show a + n₁ - b₂ = n₁ + (a - b₂) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  have hcode_inj_left : ∀ {a₁ a₂ b : ℕ}, a₁ < n₁ → a₂ < n₁ → b < n₁ →
      a₁ ≠ b → a₂ ≠ b → crossColorCode a₁ b = crossColorCode a₂ b → a₁ = a₂ := by
    intro a₁ a₂ b ha₁ ha₂ hb ha₁b ha₂b heq
    have h1 := (hcode_lt ha₁ hb ha₁b).1
    have h2 := (hcode_lt ha₂ hb ha₂b).1
    have hmod : (a₁ + n₁ - b) % n₁ = (a₂ + n₁ - b) % n₁ := by
      dsimp only [crossColorCode] at heq; omega
    by_cases hba₁ : b ≤ a₁ <;> by_cases hba₂ : b ≤ a₂
    · rw [show a₁ + n₁ - b = n₁ + (a₁ - b) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), show a₂ + n₁ - b = n₁ + (a₂ - b) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [show a₁ + n₁ - b = n₁ + (a₁ - b) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_of_lt (by omega), show a₂ + n₁ - b = n₁ + (a₂ - b) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  let crossColor (x : Fin n₁) (j : Fin m) : Fin n₂ :=
    if h : μ x = j.succ then Fin.castLE hs j.succ
    else
      ⟨n₁ + crossColorCode (μ x).1 j.succ.1, by
        have hlt := (hcode_lt (μ x).2 j.succ.2 (fun hval ↦ h (Fin.ext hval))).2
        dsimp only [crossColorCode, n₁, n₂] at *; omega⟩
  let edgeFun (u v : Fin n₂) : Fin n₂ :=
    if hu : u.1 < n₁ then
      if hv : v.1 < n₁ then
        if huv : (⟨u.1, hu⟩ : Fin n₁) ≠ ⟨v.1, hv⟩ then
          Fin.castLE hs (W₁.get ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv)
        else 0
      else crossColor ⟨u.1, hu⟩ ⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩
    else
      if hv : v.1 < n₁ then
        crossColor ⟨v.1, hv⟩ ⟨u.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩
      else
        Fin.castLE hs (modMid t₁ (⟨u.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ : Fin m).succ
          (⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ : Fin m).succ)
  have hedgeFun_oo : ∀ {u v : Fin n₂} (hu : u.1 < n₁) (hv : v.1 < n₁)
      (huv : (⟨u.1, hu⟩ : Fin n₁) ≠ ⟨v.1, hv⟩),
      edgeFun u v = Fin.castLE hs (W₁.get ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv) := by
    intro u v hu hv huv
    dsimp only [edgeFun]
    rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv),
      dite_eq_left_of_eq_true (eq_true huv)]
  have hedgeFun_on : ∀ {u v : Fin n₂} (hu : u.1 < n₁) (hv : ¬ v.1 < n₁),
      edgeFun u v = crossColor ⟨u.1, hu⟩ ⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ := by
    intro u v hu hv
    dsimp only [edgeFun]
    rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)]
  have hedgeFun_no : ∀ {u v : Fin n₂} (hu : ¬ u.1 < n₁) (hv : v.1 < n₁),
      edgeFun u v = crossColor ⟨v.1, hv⟩ ⟨u.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ := by
    intro u v hu hv
    dsimp only [edgeFun]
    rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv)]
  have hedgeFun_nn : ∀ {u v : Fin n₂} (hu : ¬ u.1 < n₁) (hv : ¬ v.1 < n₁),
      edgeFun u v = Fin.castLE hs (modMid t₁
        (⟨u.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ : Fin m).succ
        (⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ : Fin m).succ) := by
    intro u v hu hv
    dsimp only [edgeFun]
    rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]
  have hsymm : ∀ u v : Fin n₂, edgeFun v u = edgeFun u v := by
    intro u v
    by_cases hv : v.1 < n₁ <;> by_cases hu : u.1 < n₁
    · by_cases hvu : (⟨v.1, hv⟩ : Fin n₁) ≠ ⟨u.1, hu⟩
      · have huv : (⟨u.1, hu⟩ : Fin n₁) ≠ ⟨v.1, hv⟩ := hvu.symm
        rw [hedgeFun_oo hv hu hvu, hedgeFun_oo hu hv huv]
        congr 1
        exact W₁.get_comm ⟨u.1, hu⟩ ⟨v.1, hv⟩ hvu
      · push Not at hvu
        dsimp only [edgeFun]
        rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hu),
          dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv),
          dite_eq_right_of_eq_false (eq_false (not_ne_iff.mpr hvu)),
          dite_eq_right_of_eq_false (eq_false (not_ne_iff.mpr hvu.symm))]
    · rw [hedgeFun_on hv hu, hedgeFun_no hu hv]
    · rw [hedgeFun_no hv hu, hedgeFun_on hu hv]
    · rw [hedgeFun_nn hv hu, hedgeFun_nn hu hv]
      congr 1
      exact modMid_symm t₁ _ _
  let W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin n₂) :=
    SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ edgeFun u v) (fun u v _ ↦ hsymm u v)
  have hget : ∀ (u v : Fin n₂) (huv : u ≠ v), W₂.get u v huv = edgeFun u v := fun _ _ _ ↦ rfl
  refine (canEmbedTopEquitable_iff_exists_extending hn hs W₁).mpr ⟨W₂, ?_, fun i j hij ↦ ?_⟩
  · refine isEquitableSPEdgeColoring_of_colorIncidence_le_one (by omega) W₂ fun u k ↦ ?_
    rw [colorIncidence_def, Set.ncard_le_one_iff (Set.toFinite _)]
    intro v₁ v₂ hv₁ hv₂
    obtain ⟨h₁, hc₁⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v₁).mp hv₁
    obtain ⟨h₂, hc₂⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v₂).mp hv₂
    rw [hget u v₁ h₁] at hc₁
    rw [hget u v₂ h₂] at hc₂
    by_cases hu : u.1 < n₁
    · let x : Fin n₁ := ⟨u.1, hu⟩
      by_cases hk : k.1 < n₁
      · let c₀ : Fin n₁ := ⟨k.1, hk⟩
        by_cases hcμ : c₀ = μ x
        · have hv_new : ∀ (v : Fin n₂) (hv_ne : u ≠ v), edgeFun u v = k →
              ¬ v.1 < n₁ ∧
                (⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ : Fin m).succ = μ x := by
            intro v hv_ne hc
            by_cases hv : v.1 < n₁
            · have hxy : x ≠ ⟨v.1, hv⟩ :=
                fun h ↦ hv_ne (Fin.ext (by simpa [x] using congrArg Fin.val h))
              rw [hedgeFun_oo hu hv hxy] at hc
              have hc_eq : W₁.get x ⟨v.1, hv⟩ hxy = μ x := by
                have hval := congrArg Fin.val hc
                simp only [Fin.val_castLE] at hval
                exact (Fin.ext hval).trans hcμ
              exact (get_ne_missingColorOf hW₁ hxy hc_eq).elim
            · refine ⟨hv, ?_⟩
              rw [hedgeFun_on hu hv] at hc
              dsimp only [crossColor] at hc
              split_ifs at hc with hμ
              · have hval := congrArg Fin.val hc
                simp only [Fin.val_castLE] at hval
                exact (Fin.ext hval).trans hcμ
              · have hval := congrArg Fin.val hc
                dsimp at hval; omega
          obtain ⟨hnv₁, hj₁⟩ := hv_new v₁ h₁ hc₁
          obtain ⟨hnv₂, hj₂⟩ := hv_new v₂ h₂ hc₂
          have hj_eq := Fin.succ_injective _ (hj₁.trans hj₂.symm)
          have hval := congrArg Fin.val hj_eq
          dsimp at hval
          exact Fin.ext (by omega)
        · have hv_old : ∀ (v : Fin n₂) (hv_ne : u ≠ v), edgeFun u v = k →
              ∃ hv : v.1 < n₁, v ∈ ((W₁.labelGraph c₀).neighborSet x).image
                (Fin.castLE hn.le) := by
            intro v hv_ne hc
            by_cases hv : v.1 < n₁
            · have hxy : x ≠ ⟨v.1, hv⟩ :=
                fun h ↦ hv_ne (Fin.ext (by simpa [x] using congrArg Fin.val h))
              rw [hedgeFun_oo hu hv hxy] at hc
              have hget_c₀ : W₁.get x ⟨v.1, hv⟩ hxy = c₀ :=
                Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val hc)
              exact ⟨hv, ⟨v.1, hv⟩, (SimpleGraph.TopEdgeLabeling.labelGraph_adj x _).mpr
                ⟨hxy, hget_c₀⟩, Fin.ext rfl⟩
            · rw [hedgeFun_on hu hv] at hc
              dsimp only [crossColor] at hc
              split_ifs at hc with hμ
              · have hval := congrArg Fin.val hc
                simp only [Fin.val_castLE] at hval
                exact (hcμ ((Fin.ext hval.symm).trans hμ.symm)).elim
              · have hval := congrArg Fin.val hc
                dsimp at hval; omega
          obtain ⟨_, y₁, hy₁, rfl⟩ := hv_old v₁ h₁ hc₁
          obtain ⟨_, y₂, hy₂, rfl⟩ := hv_old v₂ h₂ hc₂
          by_contra hne_v
          have hy_ne : y₁ ≠ y₂ := fun h ↦ hne_v (congrArg (Fin.castLE hn.le) h)
          have hsub : ({y₁, y₂} : Set (Fin n₁)) ⊆ (W₁.labelGraph c₀).neighborSet x := by
            intro z hz
            rcases Set.mem_insert_iff.mp hz with rfl | hzy₂
            · exact hy₁
            · exact Set.mem_singleton_iff.mp hzy₂ ▸ hy₂
          have hle_nc := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_pair hy_ne, ← colorIncidence_def] at hle_nc
          have hinc1 := colorIncidence_eq_b_of_isEquitableSPEdgeColoring (t := t₁) (b := 1)
            (by simp) hW₁ x ((mem_incidentColorSet_iff_ne_missingColorOf hW₁ x c₀).mpr hcμ)
          omega
      · have hv_code : ∀ (v : Fin n₂) (hv_ne : u ≠ v), edgeFun u v = k →
            ∃ (hv : ¬ v.1 < n₁) (hμ : μ x ≠ (⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ :
              Fin m).succ),
              crossColorCode (μ x).1
                (⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ : Fin m).succ.1 = k.1 - n₁ := by
          intro v hv_ne hc
          by_cases hv : v.1 < n₁
          · have hxy : x ≠ ⟨v.1, hv⟩ :=
              fun h ↦ hv_ne (Fin.ext (by simpa [x] using congrArg Fin.val h))
            rw [hedgeFun_oo hu hv hxy] at hc
            have hval := congrArg Fin.val hc
            simp only [Fin.val_castLE] at hval
            exact (hk (hval ▸ (W₁.get x ⟨v.1, hv⟩ hxy).2)).elim
          · rw [hedgeFun_on hu hv] at hc
            dsimp only [crossColor] at hc
            split_ifs at hc with hμ
            · have hval := congrArg Fin.val hc
              simp only [Fin.val_castLE] at hval
              exact (hk (hval ▸ (Fin.succ _).2)).elim
            · have hval : n₁ + crossColorCode (μ x).1
                  (⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ : Fin m).succ.1 = k.1 :=
                congrArg Fin.val hc
              exact ⟨hv, hμ, by omega⟩
        obtain ⟨hv₁_ge, hμ₁, hχ₁⟩ := hv_code v₁ h₁ hc₁
        obtain ⟨hv₂_ge, hμ₂, hχ₂⟩ := hv_code v₂ h₂ hc₂
        let j₁ : Fin m := ⟨v₁.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩
        let j₂ : Fin m := ⟨v₂.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩
        have hval_eq := hcode_inj_right (μ x).2 j₁.succ.2 j₂.succ.2
          (fun hval ↦ hμ₁ (Fin.ext hval)) (fun hval ↦ hμ₂ (Fin.ext hval))
          (hχ₁.trans hχ₂.symm)
        have hj_val : j₁.1 = j₂.1 :=
          congrArg Fin.val (Fin.succ_injective _ (Fin.ext hval_eq))
        dsimp [j₁, j₂] at hj_val
        exact Fin.ext (by omega)
    · let j₀ : Fin m := ⟨u.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩
      by_cases hk : k.1 < n₁
      · let c₀ : Fin n₁ := ⟨k.1, hk⟩
        by_cases hcj : c₀ = j₀.succ
        · have hv_old : ∀ (v : Fin n₂) (hv_ne : u ≠ v), edgeFun u v = k →
              ∃ hv : v.1 < n₁, μ ⟨v.1, hv⟩ = j₀.succ := by
            intro v hv_ne hc
            by_cases hv : v.1 < n₁
            · refine ⟨hv, ?_⟩
              rw [hedgeFun_no hu hv] at hc
              dsimp only [crossColor] at hc
              split_ifs at hc with hμ
              · exact hμ
              · have hval := congrArg Fin.val hc
                dsimp at hval; omega
            · let j : Fin m := ⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩
              have hj₀_ne : j₀.succ ≠ j.succ := fun h ↦ hv_ne (Fin.ext (by
                have := congrArg Fin.val (Fin.succ_injective _ h)
                dsimp [j₀, j] at this; omega))
              rw [hedgeFun_nn hu hv] at hc
              have hval := congrArg Fin.val hc
              simp only [Fin.val_castLE] at hval
              have hm_eq : modMid t₁ j₀.succ j.succ = j₀.succ :=
                (Fin.ext hval).trans hcj
              exact (modMid_ne_left hj₀_ne hm_eq).elim
          obtain ⟨hv₁_lt, hμ₁⟩ := hv_old v₁ h₁ hc₁
          obtain ⟨hv₂_lt, hμ₂⟩ := hv_old v₂ h₂ hc₂
          have hx_eq := hbij.1 (hμ₁.trans hμ₂.symm)
          exact Fin.ext (by simpa using congrArg Fin.val hx_eq)
        · have hv_new : ∀ (v : Fin n₂), edgeFun u v = k →
              ∃ hv : ¬ v.1 < n₁, modMid t₁ j₀.succ
                (⟨v.1 - n₁, by dsimp [n₁, m, n₂] at *; omega⟩ : Fin m).succ = c₀ := by
            intro v hc
            by_cases hv : v.1 < n₁
            · rw [hedgeFun_no hu hv] at hc
              dsimp only [crossColor] at hc
              split_ifs at hc with hμ
              · have hval := congrArg Fin.val hc
                simp only [Fin.val_castLE] at hval
                exact (hcj (Fin.ext hval.symm)).elim
              · have hval := congrArg Fin.val hc
                dsimp at hval; omega
            · rw [hedgeFun_nn hu hv] at hc
              have hval := congrArg Fin.val hc
              simp only [Fin.val_castLE] at hval
              exact ⟨hv, Fin.ext hval⟩
          obtain ⟨hv₁_ge, hm₁⟩ := hv_new v₁ hc₁
          obtain ⟨hv₂_ge, hm₂⟩ := hv_new v₂ hc₂
          have hj_eq := Fin.succ_injective _ (modMid_right_inj t₁ j₀.succ (hm₁.trans hm₂.symm))
          have hval := congrArg Fin.val hj_eq
          dsimp at hval
          exact Fin.ext (by omega)
      · have hv_code : ∀ (v : Fin n₂), edgeFun u v = k →
            ∃ (hv : v.1 < n₁) (hμ : μ ⟨v.1, hv⟩ ≠ j₀.succ),
              crossColorCode (μ ⟨v.1, hv⟩).1 j₀.succ.1 = k.1 - n₁ := by
          intro v hc
          by_cases hv : v.1 < n₁
          · rw [hedgeFun_no hu hv] at hc
            dsimp only [crossColor] at hc
            split_ifs at hc with hμ
            · have hval := congrArg Fin.val hc
              simp only [Fin.val_castLE] at hval
              exact (hk (hval ▸ j₀.succ.2)).elim
            · have hval : n₁ + crossColorCode (μ ⟨v.1, hv⟩).1 j₀.succ.1 = k.1 :=
                congrArg Fin.val hc
              exact ⟨hv, hμ, by omega⟩
          · rw [hedgeFun_nn hu hv] at hc
            have hval := congrArg Fin.val hc
            simp only [Fin.val_castLE] at hval
            exact (hk (hval ▸ (modMid t₁ _ _).2)).elim
        obtain ⟨hv₁_lt, hμ₁, hχ₁⟩ := hv_code v₁ hc₁
        obtain ⟨hv₂_lt, hμ₂, hχ₂⟩ := hv_code v₂ hc₂
        let x₁ : Fin n₁ := ⟨v₁.1, hv₁_lt⟩
        let x₂ : Fin n₁ := ⟨v₂.1, hv₂_lt⟩
        have hμ_val := hcode_inj_left (μ x₁).2 (μ x₂).2 j₀.succ.2
          (fun hval ↦ hμ₁ (Fin.ext hval)) (fun hval ↦ hμ₂ (Fin.ext hval))
          (hχ₁.trans hχ₂.symm)
        have hx_eq := hbij.1 (Fin.ext hμ_val)
        exact Fin.ext (by simpa [x₁, x₂] using congrArg Fin.val hx_eq)
  · rw [hget, hedgeFun_oo (by simp [i.2]) (by simp [j.2]) (by simpa using hij)]
    rfl

/-- Necessary and sufficient condition for embedding an equitable `(2t₁ + 1, 2t₁)`-edge-coloring
of `K_{2t₁ + 1}` into an equitable `(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂ + 1}` (`b = 1`). -/
theorem canEmbed_iff_of_b_eq_one {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hlt : t₁ < t₂)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    CanEmbedTopEquitable (2 * t₂ + 1) (2 * t₂ + 1) (2 * t₂) W₁ ↔ 2 * t₁ ≤ t₂ := by
  refine ⟨two_mul_le_of_canEmbed_b_eq_one ht₁ hlt hW₁, fun hle ↦ ?_⟩
  rcases eq_or_lt_of_le hle with heq | hgt
  · exact canEmbed_of_eq_two_mul_b_eq_one ht₁ heq.symm hW₁
  · exact canEmbed_of_two_mul_lt_b_eq_one ht₁ hgt hW₁

end Papers.arxiv_2610_07546
