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

public import Papers.arxiv_2610_07546.ChromaticIndex
public import Papers.arxiv_2610_07546.Defs
public import Papers.arxiv_2610_07546.Necessity
public import Papers.arxiv_2610_07546.NewColorMethod
public import Papers.arxiv_2610_07546.OldColorMethod
public import Papers.arxiv_2610_07546.UnitIncidence

import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-!
# Main Embedding Theorem, Equitable Chromatic Index, and Motivating Schedule

This module completes the main results of *"Embedding equitable $(s,p)$-edge-colorings of $K_n$"*
(`arXiv:2610.07546v1`):

* `Papers.«arxiv-2610.07546».canEmbed_of_two_mul_lt_lt_four_mul` and
  `Papers.«arxiv-2610.07546».canEmbed_iff` (and arbitrary-carrier `exists_embedsInto_iff`):
  for integers `1 ≤ t₁ < t₂` and odd `1 ≤ b`, every equitable `(2t₁ + 1, 2t₁)`-edge-coloring
  of `K_{2t₁b + 1}` embeds into an equitable `(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}` if
  and only if `2 * t₁ ≤ t₂`, obtained by combining necessity (`two_mul_le_of_canEmbed`), the
  `b = 1` characterization (`canEmbed_iff_of_b_eq_one`), and iterative doubling for `b ≥ 3`
  (`canEmbed_of_eq_two_mul_ge_three` and `canEmbed_of_two_mul_lt_lt_four_mul_ge_three`) via
  `CanEmbedTopEquitable.trans`.
* `Papers.«arxiv-2610.07546».exists_isEquitableSPEdgeColoring_two_mul_add_one`: for every `1 ≤ t`
  and odd `1 ≤ b`, `K_{2tb + 1}` admits an equitable `(2t + 1, 2t)`-edge-coloring (proved
  directly when `t = 1` or `b = 1`, and via `canEmbed_iff` from `baseThreeTwoColoring` in
  general).
* `Papers.«arxiv-2610.07546».equitableChromaticIndex_eq`: exact formula for `χ'_p(K_n)` for all
  `1 ≤ p ≤ n - 1`: `p + 1` when `p` is even and `n ≡ p + 1 (mod 2p)`, and `p` otherwise.
* Section 1 motivating conference-schedule theorems and intended-domain witnesses:
  `Papers.«arxiv-2610.07546».not_canEmbed_schedule_25_to_31`,
  `Papers.«arxiv-2610.07546».canEmbed_schedule_11_to_31`, and
  `Papers.«arxiv-2610.07546».canEmbed_schedule_25_to_49`.

All results in this module—including `canEmbed_iff`, `equitableChromaticIndex_eq`, and the
sufficiency constructions invoking `Graph.bahmanianRodger_detachment`—depend only on standard Lean
axioms.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Section 1 (`L112–123`, Theorem
`\label{mainlambda1}` on `L182–190`, and Question `\label{mainquestbpreserved}` on `L212–216`)
and Section 4 (`L1672–1704`, specifically Theorem `\label{mainthm}` on `L1685–1704`).
-/

public section

namespace Papers.arxiv_2610_07546

/-! ### Sufficiency for `2t₁ < t₂ < 4t₁` across all odd `b ≥ 1` -/

/-- Sufficiency across all odd `b ≥ 1` when `2 * t₁ < t₂ < 4 * t₁`: every equitable
`(2t₁ + 1, 2t₁)`-edge-coloring of `K_{2t₁b + 1}` embeds into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}`. -/
theorem canEmbed_of_two_mul_lt_lt_four_mul {t₁ t₂ b : ℕ} (ht₁ : 1 ≤ t₁)
    (ht₁₂ : 2 * t₁ < t₂) (ht₂₁ : t₂ < 4 * t₁) (hb : 1 ≤ b) (hb_odd : Odd b)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁ := by
  rcases eq_or_lt_of_le hb with rfl | hgt
  · have aux : ∀ {n₁ n₂ : ℕ} (_ : n₁ = 2 * t₁ + 1) (_ : n₂ = 2 * t₂ + 1)
        {W : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin (2 * t₁ + 1))},
        IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W →
        CanEmbedTopEquitable n₂ (2 * t₂ + 1) (2 * t₂) W := by
      rintro _ _ rfl rfl W hW
      exact (canEmbed_iff_of_b_eq_one ht₁ (by omega) hW).mpr ht₁₂.le
    exact aux (by ring) (by ring) hW₁
  · have hb3 : 3 ≤ b := by
      rcases hb_odd with ⟨k, rfl⟩
      omega
    exact canEmbed_of_two_mul_lt_lt_four_mul_ge_three ht₁ ht₁₂ ht₂₁ hb3 hb_odd hW₁

/-! ### Main Embedding Theorem (`mainthm`) -/

private theorem canEmbed_of_two_mul_le_ge_three :
    ∀ d : ℕ, ∀ {t₁ t₂ b : ℕ}, t₂ - t₁ = d → 1 ≤ t₁ → 2 * t₁ ≤ t₂ →
      3 ≤ b → Odd b →
      ∀ {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))},
        IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁ →
        CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t₁ t₂ b hd ht₁ hle hb hb_odd W₁ hW₁
    rcases lt_or_ge t₂ (4 * t₁) with hlt₄ | hge₄
    · rcases eq_or_lt_of_le hle with heq | hgt
      · exact canEmbed_of_eq_two_mul_ge_three ht₁ heq.symm hb hb_odd hW₁
      · exact canEmbed_of_two_mul_lt_lt_four_mul_ge_three ht₁ hgt hlt₄ hb hb_odd hW₁
    · have h12 : CanEmbedTopEquitable (2 * (2 * t₁) * b + 1) (2 * (2 * t₁) + 1) (2 * (2 * t₁))
          W₁ := canEmbed_of_eq_two_mul_ge_three ht₁ rfl hb hb_odd hW₁
      refine h12.trans fun W' hW' ↦ ?_
      have hd' : t₂ - 2 * t₁ < d := by omega
      exact ih (t₂ - 2 * t₁) hd' rfl (by omega) (by omega) hb hb_odd hW'

/-- **Main embedding characterization**: for integers `1 ≤ t₁ < t₂` and odd `1 ≤ b`, an equitable
`(2t₁ + 1, 2t₁)`-edge-coloring `W₁` of `K_{2t₁b + 1}` embeds into an equitable
`(2t₂ + 1, 2t₂)`-edge-coloring of `K_{2t₂b + 1}` if and only if `2 * t₁ ≤ t₂`. -/
theorem canEmbed_iff {t₁ t₂ b : ℕ} (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂)
    (hb : 1 ≤ b) (hb_odd : Odd b)
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1))}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    CanEmbedTopEquitable (2 * t₂ * b + 1) (2 * t₂ + 1) (2 * t₂) W₁ ↔ 2 * t₁ ≤ t₂ := by
  refine ⟨two_mul_le_of_canEmbed ht₁ ht hb hb_odd hW₁, fun hle ↦ ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_gt
  · have aux : ∀ {n₁ n₂ : ℕ} (_ : n₁ = 2 * t₁ + 1) (_ : n₂ = 2 * t₂ + 1)
        {W : SimpleGraph.TopEdgeLabeling (Fin n₁) (Fin (2 * t₁ + 1))},
        IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W →
        CanEmbedTopEquitable n₂ (2 * t₂ + 1) (2 * t₂) W := by
      rintro _ _ rfl rfl W hW
      exact (canEmbed_iff_of_b_eq_one ht₁ ht hW).mpr hle
    exact aux (by ring) (by ring) hW₁
  · have hb3 : 3 ≤ b := by
      rcases hb_odd with ⟨k, rfl⟩
      omega
    exact canEmbed_of_two_mul_le_ge_three (t₂ - t₁) rfl ht₁ hle hb3 hb_odd hW₁

private theorem exists_embedsInto_of_canEmbed {V₁ V₂ C₁ C₂ : Type*} [Fintype V₂]
    [Fintype C₁] [Fintype C₂] {n₁ n₂ s₁ s₂ p₂ : ℕ}
    (hV₂ : Fintype.card V₂ = n₂)
    (hC₁ : Fintype.card C₁ = s₁) (hC₂ : Fintype.card C₂ = s₂)
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁}
    (φ₀ : (⊤ : SimpleGraph (Fin n₁)) ≃g (⊤ : SimpleGraph V₁))
    (h : ∃ W₂ : SimpleGraph.TopEdgeLabeling (Fin n₂) (Fin s₂),
      IsEquitableSPEdgeColoring ⊤ s₂ p₂ W₂ ∧
        EmbedsInto (SimpleGraph.EdgeLabeling.pullback
          (W₁.compRight (Fintype.equivFinOfCardEq hC₁)) φ₀.toHom) W₂) :
    ∃ W₂ : SimpleGraph.TopEdgeLabeling V₂ C₂,
      IsEquitableSPEdgeColoring ⊤ s₂ p₂ W₂ ∧ EmbedsInto W₁ W₂ := by
  obtain ⟨W₂, hW₂, hemb⟩ := h
  rw [embedsInto_iff] at hemb
  obtain ⟨ι, κ, hemb'⟩ := hemb
  rw [isColoringEmbedding_iff] at hemb'
  obtain ⟨hvc, hpull⟩ := hemb'
  let eC₁ : Fin s₁ ≃ C₁ := (Fintype.equivFinOfCardEq hC₁).symm
  let eV₂ : Fin n₂ ≃ V₂ := (Fintype.equivFinOfCardEq hV₂).symm
  let eC₂ : Fin s₂ ≃ C₂ := (Fintype.equivFinOfCardEq hC₂).symm
  let φV₁ : (⊤ : SimpleGraph V₁) ≃g (⊤ : SimpleGraph (Fin n₁)) := φ₀.symm
  let φV₂ : (⊤ : SimpleGraph V₂) ≃g (⊤ : SimpleGraph (Fin n₂)) :=
    { toEquiv := eV₂.symm, map_rel_iff' := by simp }
  let W₂' : SimpleGraph.TopEdgeLabeling V₂ C₂ :=
    (SimpleGraph.EdgeLabeling.pullback W₂ φV₂.toHom).compRight eC₂
  refine ⟨W₂', (isEquitableSPEdgeColoring_compRight_equiv_iff _ eC₂).mpr
    ((isEquitableSPEdgeColoring_pullback_iso_iff W₂ φV₂).mpr hW₂), embedsInto_iff.mpr ?_⟩
  let ι' : (⊤ : SimpleGraph V₁) ↪g (⊤ : SimpleGraph V₂) :=
    (φV₁.toEmbedding.trans ι).trans φV₂.symm.toEmbedding
  let κ' : C₁ ↪ C₂ := (eC₁.symm.toEmbedding.trans κ).trans eC₂.toEmbedding
  refine ⟨ι', κ', isColoringEmbedding_iff.mpr
    ⟨?_, SimpleGraph.EdgeLabeling.ext_get fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨v, hv⟩ := hvc
    refine ⟨φV₂.symm v, fun ⟨a, ha⟩ ↦ hv ⟨φV₁ a, ?_⟩⟩
    exact φV₂.symm.injective ha
  · have hget := congrArg (fun M ↦ M.get (φV₁ x) (φV₁ y) (φV₁.map_adj_iff.mpr hxy)) hpull
    simp only [SimpleGraph.EdgeLabeling.get_pullback, SimpleGraph.EdgeLabeling.compRight_get]
      at hget ⊢
    change eC₂ (W₂.get (φV₂ (ι' x)) (φV₂ (ι' y)) (φV₂.map_adj_iff.mpr (ι'.map_rel_iff.mpr hxy))) =
      eC₂ (κ (eC₁.symm (W₁.get x y hxy)))
    have hιx : φV₂ (ι' x) = ι (φV₁ x) := by simp [ι', φV₂]
    have hιy : φV₂ (ι' y) = ι (φV₁ y) := by simp [ι', φV₂]
    have hW2eq :
        W₂.get (φV₂ (ι' x)) (φV₂ (ι' y)) (φV₂.map_adj_iff.mpr (ι'.map_rel_iff.mpr hxy)) =
        W₂.get (ι (φV₁ x)) (ι (φV₁ y)) (ι.map_rel_iff.mpr (φV₁.map_adj_iff.mpr hxy)) := by
      simp [SimpleGraph.EdgeLabeling.get_eq, hιx, hιy]
    have hW1eq : φ₀ (φV₁ x) = x ∧ φ₀ (φV₁ y) = y :=
      ⟨φ₀.apply_symm_apply x, φ₀.apply_symm_apply y⟩
    have hW1get :
        W₁.get (φ₀ (φV₁ x)) (φ₀ (φV₁ y)) (φ₀.injective.ne (φV₁.map_adj_iff.mpr hxy)) =
        W₁.get x y hxy := by
      simp [SimpleGraph.EdgeLabeling.get_eq, hW1eq]
    rw [hW2eq, hget]
    change eC₂ (κ (eC₁.symm (W₁.get (φ₀ (φV₁ x)) (φ₀ (φV₁ y)) _))) = _
    rw [hW1get]

/-- Arbitrary-carrier version of the main embedding characterization for equitable
`(2t₁ + 1, 2t₁)`-edge-colorings of finite complete graphs. -/
theorem exists_embedsInto_iff {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype C₂] {t₁ t₂ b : ℕ} (ht₁ : 1 ≤ t₁) (ht : t₁ < t₂)
    (hb : 1 ≤ b) (hb_odd : Odd b)
    (hV₁ : Fintype.card V₁ = 2 * t₁ * b + 1) (hV₂ : Fintype.card V₂ = 2 * t₂ * b + 1)
    (hC₂ : Fintype.card C₂ = 2 * t₂ + 1)
    {W₁ : SimpleGraph.TopEdgeLabeling V₁ C₁}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁) :
    (∃ W₂ : SimpleGraph.TopEdgeLabeling V₂ C₂,
      IsEquitableSPEdgeColoring ⊤ (2 * t₂ + 1) (2 * t₂) W₂ ∧ EmbedsInto W₁ W₂) ↔
      2 * t₁ ≤ t₂ := by
  have hnatC : Nat.card C₁ = 2 * t₁ + 1 := hW₁.natCard_eq
  have : Finite C₁ := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype C₁ := Fintype.ofFinite C₁
  constructor
  · rintro ⟨W₂, hW₂, hemb⟩
    exact two_mul_le_of_embedsInto ht₁ ht hb hb_odd hV₁ hV₂ hW₁ hW₂ hemb
  · intro hle
    have hC₁ : Fintype.card C₁ = 2 * t₁ + 1 := by simpa [Nat.card_eq_fintype_card] using hnatC
    let eV₁ := (Fintype.equivFinOfCardEq hV₁).symm
    let eC₁ := Fintype.equivFinOfCardEq hC₁
    let φ₁ : (⊤ : SimpleGraph (Fin (2 * t₁ * b + 1))) ≃g (⊤ : SimpleGraph V₁) :=
      { toEquiv := eV₁, map_rel_iff' := by simp }
    let W₁' : SimpleGraph.TopEdgeLabeling (Fin (2 * t₁ * b + 1)) (Fin (2 * t₁ + 1)) :=
      SimpleGraph.EdgeLabeling.pullback (W₁.compRight eC₁) φ₁.toHom
    have hW₁' : IsEquitableSPEdgeColoring ⊤ (2 * t₁ + 1) (2 * t₁) W₁' :=
      (isEquitableSPEdgeColoring_pullback_iso_iff _ φ₁).mpr
        ((isEquitableSPEdgeColoring_compRight_equiv_iff W₁ eC₁).mpr hW₁)
    have hcan := (canEmbed_iff ht₁ ht hb hb_odd hW₁').mpr hle
    rw [canEmbedTopEquitable_iff] at hcan
    exact exists_embedsInto_of_canEmbed hV₂ hC₁ hC₂ φ₁ hcan

/-! ### Existence of Equitable `(2t + 1, 2t)`-Edge-Colorings and Exact Chromatic Index -/

/-- **Existence of equitable `(2t + 1, 2t)`-edge-colorings of `K_{2tb + 1}`**: for every `1 ≤ t`
and odd `1 ≤ b`, `K_{2tb + 1}` admits an equitable `(2t + 1, 2t)`-edge-coloring. -/
theorem exists_isEquitableSPEdgeColoring_two_mul_add_one {t b : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b)
    (hb_odd : Odd b) :
    ∃ W : SimpleGraph.TopEdgeLabeling (Fin (2 * t * b + 1)) (Fin (2 * t + 1)),
      IsEquitableSPEdgeColoring ⊤ (2 * t + 1) (2 * t) W := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · exact ⟨by simpa using baseThreeTwoColoring b, by
      simpa using isEquitableSPEdgeColoring_baseThreeTwo hb hb_odd⟩
  · have hbase := isEquitableSPEdgeColoring_baseThreeTwo hb hb_odd
    have hcan := (canEmbed_iff (t₁ := 1) (t₂ := t) le_rfl ht2 hb hb_odd hbase).mpr (by omega)
    rw [canEmbedTopEquitable_iff] at hcan
    obtain ⟨W₂, hW₂, _⟩ := hcan
    exact ⟨W₂, hW₂⟩

/-- **Equitable `p`-chromatic index formula**: for all `1 ≤ p ≤ n - 1`,
`equitableChromaticIndex p n = if Even p ∧ n % (2 * p) = p + 1 then p + 1 else p`. -/
theorem equitableChromaticIndex_eq {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    equitableChromaticIndex p n =
      if Even p ∧ n % (2 * p) = p + 1 then p + 1 else p := by
  split_ifs with hspec
  · obtain ⟨⟨t, hp2t⟩, hmod⟩ := hspec
    have hp_eq' : p = 2 * t := by omega
    have ht : 1 ≤ t := by omega
    let x := n / (2 * p)
    have hdiv := Nat.div_add_mod n (2 * p)
    rw [hmod] at hdiv
    have hb_odd : Odd (2 * x + 1) := ⟨x, rfl⟩
    have hn_eq : n = 2 * t * (2 * x + 1) + 1 := by
      have hdiv' : 2 * p * x + (p + 1) = n := hdiv
      rw [hp_eq'] at hdiv'
      have hcalc : 2 * (2 * t) * x + (2 * t + 1) = 2 * t * (2 * x + 1) + 1 := by ring
      omega
    have hp_eq : p + 1 = 2 * t + 1 := by omega
    have hex_aux : ∀ {n' s' p' : ℕ}, n' = 2 * t * (2 * x + 1) + 1 →
        s' = 2 * t + 1 → p' = 2 * t →
        ∃ W : SimpleGraph.TopEdgeLabeling (Fin n') (Fin s'),
          IsEquitableSPEdgeColoring ⊤ s' p' W := by
      rintro _ _ _ rfl rfl rfl
      exact exists_isEquitableSPEdgeColoring_two_mul_add_one ht
        (by omega : 1 ≤ 2 * x + 1) hb_odd
    have hex := hex_aux hn_eq hp_eq hp_eq'
    exact le_antisymm (equitableChromaticIndex_le_of_exists hex)
      (add_one_le_equitableChromaticIndex_of_special hp hpn ⟨⟨t, hp2t⟩, hmod⟩ hex)
  · exact equitableChromaticIndex_eq_of_not_special hp hpn hspec

/-! ### Section 1 Motivating Convention Schedule and Positive Intended-Domain Witnesses -/

/-- **Motivating convention schedule impossibility**: an equitable `(9, 8)`-edge-coloring of
`K_{25}` (`t₁ = 4`, `b = 3`) cannot embed into any equitable `(11, 10)`-edge-coloring of `K_{31}`
(`t₂ = 5`, `b = 3`), because `2 * 4 = 8 > 5`. -/
theorem not_canEmbed_schedule_25_to_31
    {W₁ : SimpleGraph.TopEdgeLabeling (Fin 25) (Fin 9)}
    (hW₁ : IsEquitableSPEdgeColoring ⊤ 9 8 W₁) :
    ¬ CanEmbedTopEquitable 31 11 10 W₁ := by
  intro h
  have hle := (canEmbed_iff (t₁ := 4) (t₂ := 5) (b := 3)
    (by omega) (by omega) (by omega) ⟨1, rfl⟩ hW₁).mp h
  omega

/-- **Inhabited positive conference-schedule witness (`K_{11} → K_{31}`)**: with `t₁ = 1`, `t₂ = 3`,
and odd incidence parameter `b = 5` (`1 ≤ t₁ < t₂`, `2 * t₁ ≤ t₂`), there exists an equitable
`(3, 2)`-edge-coloring of `K_{11}` that embeds into an equitable `(7, 6)`-edge-coloring of
`K_{31}` (used as the running example `n₁ b = 11 · 5 = 18 · 3 + 1` in Subsection 3.3). -/
theorem canEmbed_schedule_11_to_31 :
    ∃ W₁ : SimpleGraph.TopEdgeLabeling (Fin 11) (Fin 3),
      IsEquitableSPEdgeColoring ⊤ 3 2 W₁ ∧ CanEmbedTopEquitable 31 7 6 W₁ := by
  refine ⟨baseThreeTwoColoring 5,
    isEquitableSPEdgeColoring_baseThreeTwo (by omega) ⟨2, rfl⟩, ?_⟩
  exact (canEmbed_iff (t₁ := 1) (t₂ := 3) (b := 5) (by omega) (by omega) (by omega) ⟨2, rfl⟩
    (isEquitableSPEdgeColoring_baseThreeTwo (by omega) ⟨2, rfl⟩)).mpr (by omega)

/-- **Inhabited expanded convention schedule (`K_{25} → K_{49}`)**: there exists an equitable
`(9, 8)`-edge-coloring of `K_{25}` (`t₁ = 4`, `b = 3`) that embeds into an equitable
`(17, 16)`-edge-coloring of `K_{49}` (`t₂ = 8`, `b = 3`), realizing the minimal valid expansion
of the Section 1 `n₁ = 25, p₁ = 8, b = 3` convention schedule. -/
theorem canEmbed_schedule_25_to_49 :
    ∃ W₁ : SimpleGraph.TopEdgeLabeling (Fin 25) (Fin 9),
      IsEquitableSPEdgeColoring ⊤ 9 8 W₁ ∧ CanEmbedTopEquitable 49 17 16 W₁ := by
  obtain ⟨W₁, hW₁⟩ :=
    exists_isEquitableSPEdgeColoring_two_mul_add_one (t := 4) (b := 3) (by omega) (by omega)
      ⟨1, rfl⟩
  refine ⟨W₁, hW₁, ?_⟩
  exact (canEmbed_iff (t₁ := 4) (t₂ := 8) (b := 3) (by omega) (by omega) (by omega) ⟨1, rfl⟩
    hW₁).mpr (by omega)

end Papers.arxiv_2610_07546
