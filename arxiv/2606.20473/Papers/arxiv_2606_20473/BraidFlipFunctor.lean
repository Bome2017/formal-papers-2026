module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.CaterpillarPatchEmbed
public import Papers.arxiv_2606_20473.OrthogonalRepresentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Theorem 2.1: Groupoid Homomorphism $\mathrm{ColB}(n) \to \overset{abc}{\mathcal{G}}^4_{n+3}$

Formalization of Section 2.1 (`main-en.tex` L256--305, Equation `eq:group_map`, and Theorem 2.1
`theo:col_braids_repr`) of `main-en.tex` (`arXiv:2606.20473`),
together with the composite rational and complex-orthogonal matrix representations of
`ColoredBraidGroupoid n`.

## Main declarations

- `Papers.arxiv_2606_20473.elemQuads`, `Papers.arxiv_2606_20473.elemTrace`: elementary
  half-twist diagonal-flip sequences on `stdBaseFlipTriangulation n`.
- `Papers.arxiv_2606_20473.FlipBraidPair`, `Papers.arxiv_2606_20473.braidToFlipPair`:
  semidirect-type pair group of permutations and flip-groupoid morphisms receiving `BraidGroup n`
  via `TauCeti.BraidGroup.lift`.
- `Papers.arxiv_2606_20473.colBraidToFlipGroupoidStd`,
  `Papers.arxiv_2606_20473.colBraidToFlipGroupoid`: **Theorem 2.1** (`theo:col_braids_repr`),
  functor $\mathrm{ColB}(n) \to \overset{abc}{\mathcal{G}}^4_{n+3}$ for `stdOuter n` and for any
  injective outer boundary `outer : Fin 3 → Fin (n + 3)`.
- `Papers.arxiv_2606_20473.colBraidRationalFieldRep`,
  `Papers.arxiv_2606_20473.colBraidRationalRep`,
  `Papers.arxiv_2606_20473.colBraidOrthogRep`: composite $(2n+1) \times (2n+1)$ matrix
  representations of `ColoredBraidGroupoid n`.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry

/-! ### 1. Elementary Half-Twist Quad Traces -/

theorem transposition_inv_eq {n : ℕ} (i : Fin (n - 1)) :
    (TauCeti.BraidGroup.transposition i)⁻¹ = TauCeti.BraidGroup.transposition i :=
  inv_eq_iff_mul_eq_one.mpr (TauCeti.BraidGroup.transposition_mul_self i)

@[simp] theorem coloringPerm_symm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (coloringPerm n σ).symm = coloringPerm n σ⁻¹ := rfl

@[simp] theorem permFlipFunctor_map_eqToHomFlip {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)} (h : H₁ = H₂) :
    (permFlipFunctor n σ).map (eqToHomFlip h) =
      eqToHomFlip (congrArg (mapPermFlipTriangulation σ) h) := by
  subst h; simp

@[simp] theorem eqToHomFlip_trans_assoc {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ H₃ H₄ : FlipTriangulation n outer} (h₁ : H₁ = H₂) (h₂ : H₂ = H₃)
    (f : (⟨H₃⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H₄⟩) :
    eqToHomFlip h₁ ≫ eqToHomFlip h₂ ≫ f = eqToHomFlip (h₁.trans h₂) ≫ f := by
  rw [← Category.assoc, eqToHomFlip_trans]

theorem eqToHomFlip_self_id {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H : FlipTriangulation n outer} (h : H = H) :
    eqToHomFlip h = 𝟙 (⟨H⟩ : AbstractFlipGroupoid n outer) :=
  eqToHomFlip_refl H

theorem eqToHomFlip_self_comp {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H H' : FlipTriangulation n outer} (h : H = H)
    (f : (⟨H⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H'⟩) :
    eqToHomFlip h ≫ f = f := by
  rw [eqToHomFlip_self_id, Category.id_comp]

/-- Action of `σ : Equiv.Perm (Fin n)` on morphisms of `AbstractFlipGroupoid n (stdOuter n)` with
explicit `mapPermFlipTriangulation` endpoints. -/
@[expose] noncomputable def mapPermHom {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)}
    (g : (⟨H₁⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H₂⟩) :
    (⟨mapPermFlipTriangulation σ H₁⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶
      ⟨mapPermFlipTriangulation σ H₂⟩ :=
  (permFlipFunctor n σ).map g

@[simp] theorem mapPermHom_id {n : ℕ} (σ : Equiv.Perm (Fin n))
    (H : FlipTriangulation n (stdOuter n)) :
    mapPermHom σ (𝟙 (⟨H⟩ : AbstractFlipGroupoid n (stdOuter n))) =
      𝟙 (⟨mapPermFlipTriangulation σ H⟩ : AbstractFlipGroupoid n (stdOuter n)) :=
  (permFlipFunctor n σ).map_id ⟨H⟩

theorem mapPermHom_comp {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H₁ H₂ H₃ : FlipTriangulation n (stdOuter n)}
    (f : (⟨H₁⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H₂⟩)
    (g : (⟨H₂⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H₃⟩) :
    mapPermHom σ (f ≫ g) = mapPermHom σ f ≫ mapPermHom σ g :=
  (permFlipFunctor n σ).map_comp f g

@[simp] theorem mapPermHom_eqToHomFlip {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)} (h : H₁ = H₂) :
    mapPermHom σ (eqToHomFlip h) =
      eqToHomFlip (congrArg (mapPermFlipTriangulation σ) h) := by
  subst h; exact mapPermHom_id σ _

theorem mapPermHom_congr {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : σ = τ)
    {H₁ H₂ : FlipTriangulation n (stdOuter n)}
    (g : (⟨H₁⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H₂⟩) :
    mapPermHom σ g =
      eqToHomFlip (by rw [h]) ≫ mapPermHom τ g ≫ eqToHomFlip (by rw [h]) := by
  subst h; simp

theorem mapPermHom_one {n : ℕ} {H₁ H₂ : FlipTriangulation n (stdOuter n)}
    (g : (⟨H₁⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H₂⟩) :
    mapPermHom 1 g =
      eqToHomFlip (mapPermFlipTriangulation_one H₁) ≫ g ≫
        eqToHomFlip (mapPermFlipTriangulation_one H₂).symm :=
  permFlipFunctor_one_map g

theorem mapPermHom_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)}
    (g : (⟨H₁⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶ ⟨H₂⟩) :
    mapPermHom (σ * τ) g =
      eqToHomFlip (mapPermFlipTriangulation_mul σ τ H₁) ≫
        mapPermHom σ (mapPermHom τ g) ≫
        eqToHomFlip (mapPermFlipTriangulation_mul σ τ H₂).symm :=
  permFlipFunctor_mul_map σ τ g

theorem toHom_mapPerm_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    {H₁ H₂ : FlipTriangulation n (stdOuter n)} {qs : List (Quad (n + 3))}
    (tr : GlobalQuadTrace H₁ qs H₂) :
    (tr.mapPerm σ).toHom = mapPermHom σ tr.toHom :=
  GlobalQuadTrace.toHom_mapPerm σ tr

theorem coloringPerm_transposition_vChain {n : ℕ} (i : Fin (n - 1)) (r : Fin (n + 1)) :
    coloringPerm n (TauCeti.BraidGroup.transposition i) (vChain n r) =
      if r.1 = i.1 then vChain n ⟨i.1 + 1, by have := i.2; omega⟩
      else if r.1 = i.1 + 1 then vChain n ⟨i.1, by have := i.2; omega⟩
      else vChain n r := by
  by_cases hr : r.1 < n
  · have hv : vChain n r = ⟨(⟨r.1, hr⟩ : Fin n).1 + 3, by omega⟩ := by
      rw [vChain_def]; simp [hr]
    rw [hv, coloringPerm_add_three]
    have htr := TauCeti.BraidGroup.val_transposition_apply i ⟨r.1, hr⟩
    dsimp only at htr
    have hi0 : i.1 < n := by have := i.2; omega
    have hi1 : i.1 + 1 < n := by have := i.2; omega
    split_ifs with h0 h1
    · have hrhs : (vChain n ⟨i.1 + 1, by omega⟩).1 = i.1 + 1 + 3 := by rw [vChain_def]; simp [hi1]
      apply Fin.ext; dsimp only; rw [htr, hrhs]; split_ifs; omega
    · have hrhs : (vChain n ⟨i.1, by omega⟩).1 = i.1 + 3 := by rw [vChain_def]; simp [hi0]
      apply Fin.ext; dsimp only; rw [htr, hrhs]; split_ifs; omega
    · apply Fin.ext; dsimp only; rw [htr]; split_ifs; omega
  · have hrn : r.1 = n := by omega
    have h0 : r.1 ≠ i.1 := by have := i.2; omega
    have h1 : r.1 ≠ i.1 + 1 := by have := i.2; omega
    simp only [h0, h1, ↓reduceIte]
    have hv : vChain n r = ⟨2, by omega⟩ := by rw [vChain_def]; simp [hr]
    rw [hv, coloringPerm_two]

private lemma coloringPerm_vChain_eq_left {n : ℕ} {i : Fin (n - 1)} {r : Fin (n + 1)}
    (h : r.1 = i.1) :
    coloringPerm n (TauCeti.BraidGroup.transposition i) (vChain n r) =
      vChain n ⟨i.1 + 1, by have := i.2; omega⟩ := by
  rw [coloringPerm_transposition_vChain]; simp only [h, ↓reduceIte]

private lemma coloringPerm_vChain_eq_right {n : ℕ} {i : Fin (n - 1)} {r : Fin (n + 1)}
    (h : r.1 = i.1 + 1) :
    coloringPerm n (TauCeti.BraidGroup.transposition i) (vChain n r) =
      vChain n ⟨i.1, by have := i.2; omega⟩ := by
  have h0 : i.1 + 1 ≠ i.1 := by omega
  rw [coloringPerm_transposition_vChain]; simp only [h, h0, ↓reduceIte]

private lemma coloringPerm_vChain_of_ne {n : ℕ} {i : Fin (n - 1)} {r : Fin (n + 1)}
    (h0 : r.1 ≠ i.1) (h1 : r.1 ≠ i.1 + 1) :
    coloringPerm n (TauCeti.BraidGroup.transposition i) (vChain n r) = vChain n r := by
  rw [coloringPerm_transposition_vChain]; simp only [h0, h1, ↓reduceIte]

private lemma mk_congr_tri {V : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    {h1 : a₁ ≠ b₁} {h2 : b₁ ≠ c₁} {h3 : c₁ ≠ a₁}
    {h1' : a₂ ≠ b₂} {h2' : b₂ ≠ c₂} {h3' : c₂ ≠ a₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    OrientedTriangle.mk a₁ b₁ c₁ h1 h2 h3 = OrientedTriangle.mk a₂ b₂ c₂ h1' h2' h3' := by
  subst ha hb hc; rfl

private lemma vChain_congr {n : ℕ} {a b : Fin (n + 1)} (h : a.1 = b.1) :
    vChain n a = vChain n b := congrArg (vChain n) (Fin.ext h)

private lemma embInit_val_zero {n k : ℕ} {hk : k ≤ n} (x : Fin (k + 3))
    (hx : decide (x.1 = 0) = true) : embInit n k hk x = 0 := by
  have hxv : x.1 = 0 := of_decide_eq_true hx
  change embInitFun n k hk x = _; rw [embInitFun_def]; simp [hxv]
private lemma embInit_val_one {n k : ℕ} {hk : k ≤ n} (x : Fin (k + 3))
    (hx : decide (x.1 = 1) = true) : embInit n k hk x = 1 := by
  have hxv : x.1 = 1 := of_decide_eq_true hx
  change embInitFun n k hk x = _; rw [embInitFun_def]; simp [hxv]
private lemma embInit_val_two {n k : ℕ} {hk : k ≤ n} (x : Fin (k + 3))
    (hx : decide (x.1 = 2) = true) : embInit n k hk x = vChain n ⟨k, by omega⟩ := by
  have hxv : x.1 = 2 := of_decide_eq_true hx
  change embInitFun n k hk x = _; rw [embInitFun_def]; simp [hxv]
private lemma embInit_val_ge3 {n k : ℕ} {hk : k ≤ n} (x : Fin (k + 3)) (v : ℕ)
    (hx : decide (x.1 = v + 3) = true) :
    embInit n k hk x = vChain n ⟨v, by have := of_decide_eq_true hx; have := x.2; omega⟩ := by
  have hxv : x.1 = v + 3 := of_decide_eq_true hx
  change embInitFun n k hk x = _; rw [embInitFun_def]
  have h0 : x.1 ≠ 0 := by omega
  have h1 : x.1 ≠ 1 := by omega
  have h2 : x.1 ≠ 2 := by omega
  simp only [h0, h1, h2, ↓reduceIte]; exact vChain_congr (by dsimp only; omega)
private lemma embShift_val_zero {n r k : ℕ} {hr : 1 ≤ r} {hrk : r + k ≤ n} (x : Fin (k + 4))
    (hx : decide (x.1 = 0) = true) : embShift n r k hr hrk x = 0 := by
  have hxv : x.1 = 0 := of_decide_eq_true hx
  change embShiftFun n r k hr hrk x = _; rw [embShiftFun_def]; simp [hxv]
private lemma embShift_val_one {n r k : ℕ} {hr : 1 ≤ r} {hrk : r + k ≤ n} (x : Fin (k + 4))
    (hx : decide (x.1 = 1) = true) : embShift n r k hr hrk x = 1 := by
  have hxv : x.1 = 1 := of_decide_eq_true hx
  change embShiftFun n r k hr hrk x = _; rw [embShiftFun_def]; simp [hxv]
private lemma embShift_val_two {n r k : ℕ} {hr : 1 ≤ r} {hrk : r + k ≤ n} (x : Fin (k + 4))
    (hx : decide (x.1 = 2) = true) : embShift n r k hr hrk x = vChain n ⟨r + k, by omega⟩ := by
  have hxv : x.1 = 2 := of_decide_eq_true hx
  change embShiftFun n r k hr hrk x = _; rw [embShiftFun_def]; simp [hxv]
private lemma embShift_val_ge3 {n r k : ℕ} {hr : 1 ≤ r} {hrk : r + k ≤ n} (x : Fin (k + 4))
    (v : ℕ) (hx : decide (x.1 = v + 3) = true) :
    embShift n r k hr hrk x =
      vChain n ⟨r - 1 + v, by have := of_decide_eq_true hx; have := x.2; omega⟩ := by
  have hxv : x.1 = v + 3 := of_decide_eq_true hx
  change embShiftFun n r k hr hrk x = _; rw [embShiftFun_def]
  have h0 : x.1 ≠ 0 := by omega
  have h1 : x.1 ≠ 1 := by omega
  have h2 : x.1 ≠ 2 := by omega
  simp only [h0, h1, h2, ↓reduceIte]; exact vChain_congr (by dsimp only; omega)

private lemma coloringPerm_inv_transposition_comp_embInit {n k : ℕ} (hk : k ≤ n)
    {s : Fin (n - 1)} (hs : s.1 + 1 < k) {a b : Fin (k + 3)}
    (ha : a.1 = s.1 + 3) (hb : b.1 = s.1 + 4) :
    coloringPerm n (TauCeti.BraidGroup.transposition s)⁻¹ ∘ embInit n k hk =
      embInit n k hk ∘ Equiv.swap a b := by
  funext x
  rw [Function.comp_apply, Function.comp_apply, transposition_inv_eq]
  change coloringPerm n (TauCeti.BraidGroup.transposition s) (embInitFun n k hk x) =
    embInitFun n k hk (Equiv.swap a b x)
  rw [embInitFun_def, embInitFun_def]
  by_cases hxa : x = a
  · subst hxa; rw [Equiv.swap_apply_left]
    simp only [show x.1 ≠ 0 by omega, show x.1 ≠ 1 by omega, show x.1 ≠ 2 by omega,
      show b.1 ≠ 0 by omega, show b.1 ≠ 1 by omega, show b.1 ≠ 2 by omega, ↓reduceIte]
    rw [coloringPerm_vChain_eq_left (by dsimp only; omega)]
    exact vChain_congr (by dsimp only; omega)
  · by_cases hxb : x = b
    · subst hxb; rw [Equiv.swap_apply_right]
      simp only [show x.1 ≠ 0 by omega, show x.1 ≠ 1 by omega, show x.1 ≠ 2 by omega,
        show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, show a.1 ≠ 2 by omega, ↓reduceIte]
      rw [coloringPerm_vChain_eq_right (by dsimp only; omega)]
      exact vChain_congr (by dsimp only; omega)
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      split_ifs with h0 h1 h2
      · exact coloringPerm_zero n _
      · exact coloringPerm_one n _
      · exact coloringPerm_vChain_of_ne (by dsimp only; omega) (by dsimp only; omega)
      · have hne1 : x.1 ≠ a.1 := fun h ↦ hxa (Fin.ext h)
        have hne2 : x.1 ≠ b.1 := fun h ↦ hxb (Fin.ext h)
        exact coloringPerm_vChain_of_ne (by dsimp only; omega) (by dsimp only; omega)

private lemma coloringPerm_inv_transposition_comp_embShift {n r k : ℕ} (hr : 1 ≤ r)
    (hrk : r + k ≤ n) {s : Fin (n - 1)} (hs_lo : r - 1 ≤ s.1) (hs_hi : s.1 + 1 < r + k)
    {a b : Fin (k + 4)} (ha : a.1 = s.1 - (r - 1) + 3) (hb : b.1 = s.1 - (r - 1) + 4) :
    coloringPerm n (TauCeti.BraidGroup.transposition s)⁻¹ ∘ embShift n r k hr hrk =
      embShift n r k hr hrk ∘ Equiv.swap a b := by
  funext x
  rw [Function.comp_apply, Function.comp_apply, transposition_inv_eq]
  change coloringPerm n (TauCeti.BraidGroup.transposition s) (embShiftFun n r k hr hrk x) =
    embShiftFun n r k hr hrk (Equiv.swap a b x)
  rw [embShiftFun_def, embShiftFun_def]
  by_cases hxa : x = a
  · subst hxa; rw [Equiv.swap_apply_left]
    simp only [show x.1 ≠ 0 by omega, show x.1 ≠ 1 by omega, show x.1 ≠ 2 by omega,
      show b.1 ≠ 0 by omega, show b.1 ≠ 1 by omega, show b.1 ≠ 2 by omega, ↓reduceIte]
    rw [coloringPerm_vChain_eq_left (by dsimp only; omega)]
    exact vChain_congr (by dsimp only; omega)
  · by_cases hxb : x = b
    · subst hxb; rw [Equiv.swap_apply_right]
      simp only [show x.1 ≠ 0 by omega, show x.1 ≠ 1 by omega, show x.1 ≠ 2 by omega,
        show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, show a.1 ≠ 2 by omega, ↓reduceIte]
      rw [coloringPerm_vChain_eq_right (by dsimp only; omega)]
      exact vChain_congr (by dsimp only; omega)
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      split_ifs with h0 h1 h2
      · exact coloringPerm_zero n _
      · exact coloringPerm_one n _
      · exact coloringPerm_vChain_of_ne (by dsimp only; omega) (by dsimp only; omega)
      · have hne1 : x.1 ≠ a.1 := fun h ↦ hxa (Fin.ext h)
        have hne2 : x.1 ≠ b.1 := fun h ↦ hxb (Fin.ext h)
        exact coloringPerm_vChain_of_ne (by dsimp only; omega) (by dsimp only; omega)

/-- Local 3-flip sequence on `Fin 5` realizing the `i = 0` half-twist (`swap 3 4`). -/
@[expose] def elem0QuadsLoc : List (Quad 5) :=
  [(1, 2, 4, 3), (0, 1, 3, 4), (2, 0, 4, 3)]

/-- Local 4-flip sequence on `Fin 6` realizing the `i ≥ 1` half-twist (`swap 4 5`). -/
@[expose] def elemPosQuadsLoc : List (Quad 6) :=
  [(5, 4, 1, 2), (0, 3, 4, 5), (4, 5, 3, 1), (2, 0, 5, 4)]

/-- Global diagonal-flip quad list for the elementary braid generator $\sigma_i$. -/
@[expose] def elemQuads (n : ℕ) (i : Fin (n - 1)) : List (Quad (n + 3)) :=
  if hi : i.1 = 0 then
    elem0QuadsLoc.map (mapQuad (embInit n 2 (by have := i.2; omega)))
  else
    elemPosQuadsLoc.map (mapQuad (embShift n i.1 2 (by omega) (by have := i.2; omega)))

private lemma elem0_eval_ok :
    (match evalPatchWalk (forbInit 2) (initPatchTris 2) elem0QuadsLoc with
      | some P_end => samePatch P_end (mapPermPatch (Equiv.swap (3 : Fin 5) 4) (initPatchTris 2))
      | none => false) = true := by
  decide

private lemma elemPos_eval_ok :
    (match evalPatchWalk (forbShift 2) (shiftPatchTris 2) elemPosQuadsLoc with
      | some P_end => samePatch P_end (mapPermPatch (Equiv.swap (4 : Fin 6) 5) (shiftPatchTris 2))
      | none => false) = true := by
  decide

private lemma coloringPerm_embInit2 {n : ℕ} (i : Fin (n - 1)) (hi : i.1 = 0) (hk : 2 ≤ n)
    (x : Fin 5) :
    coloringPerm n (TauCeti.BraidGroup.transposition i) (embInit n 2 hk x) =
      embInit n 2 hk (Equiv.swap (3 : Fin 5) 4 x) := by
  fin_cases x <;> dsimp only
  · rw [embInit_val_zero _ (by decide), embInit_val_zero _ (by decide), coloringPerm_zero]
  · rw [embInit_val_one _ (by decide), embInit_val_one _ (by decide), coloringPerm_one]
  · rw [embInit_val_two _ (by decide), embInit_val_two _ (by decide),
      coloringPerm_vChain_of_ne (by dsimp only; omega) (by dsimp only; omega)]
  · rw [embInit_val_ge3 _ 0 (by decide), embInit_val_ge3 _ 1 (by decide),
      coloringPerm_vChain_eq_left (by dsimp only; omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  · rw [embInit_val_ge3 _ 1 (by decide), embInit_val_ge3 _ 0 (by decide),
      coloringPerm_vChain_eq_right (by dsimp only; omega)]
    congr 1; apply Fin.ext; dsimp only; omega

private lemma initRestTris_fixed_transposition0 {n : ℕ} (i : Fin (n - 1)) (hi : i.1 = 0)
    (t : OrientedTriangle (Fin (n + 3))) :
    t ∈ initRestTris n 2 ↔
      mapOrientedTriangle (coloringPerm n (TauCeti.BraidGroup.transposition i)).symm t ∈
        initRestTris n 2 := by
  let φ := coloringPerm n (TauCeti.BraidGroup.transposition i)
  have hfix : ∀ t₀ ∈ initRestTris n 2, mapOrientedTriangle φ t₀ = t₀ ∧
      mapOrientedTriangle φ.symm t₀ = t₀ := by
    intro t₀ ht₀
    simp only [initRestTris_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at ht₀
    obtain ⟨idx, hge, rfl⟩ := ht₀
    have h_eq : mapOrientedTriangle φ (stdBaseTriAt n idx) = stdBaseTriAt n idx := by
      rcases idx with ⟨⟩ | j | j
      · nomatch hge
      · simp only [initRestPred_inr_inl, decide_eq_true_eq] at hge
        dsimp only [stdBaseTriAt_inr_inl]; rw [mapOrientedTriangle_mk]
        refine mk_congr_tri (coloringPerm_zero n _) ?_ ?_
        · exact coloringPerm_vChain_of_ne (by simp; omega) (by simp; omega)
        · exact coloringPerm_vChain_of_ne (by simp; omega) (by simp; omega)
      · simp only [initRestPred_inr_inr, decide_eq_true_eq] at hge
        dsimp only [stdBaseTriAt_inr_inr]; rw [mapOrientedTriangle_mk]
        refine mk_congr_tri (coloringPerm_one n _) ?_ ?_
        · exact coloringPerm_vChain_of_ne (by simp; omega) (by simp; omega)
        · exact coloringPerm_vChain_of_ne (by simp; omega) (by simp; omega)
    exact ⟨h_eq, by simpa [φ, coloringPerm_symm, transposition_inv_eq] using h_eq⟩
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [(hfix t ht).2]; exact ht
  · have h1 := (hfix _ ht).1
    have h2 : mapOrientedTriangle φ (mapOrientedTriangle φ.symm t) = t :=
      (mapOrientedTriangleEquiv φ).right_inv t
    rw [h2.symm.trans h1]; exact ht

private lemma coloringPerm_embShift2 {n : ℕ} (i : Fin (n - 1)) (hi : 1 ≤ i.1) (hrk : i.1 + 2 ≤ n)
    (x : Fin 6) :
    coloringPerm n (TauCeti.BraidGroup.transposition i) (embShift n i.1 2 hi hrk x) =
      embShift n i.1 2 hi hrk (Equiv.swap (4 : Fin 6) 5 x) := by
  fin_cases x <;> dsimp only
  · rw [embShift_val_zero _ (by decide), embShift_val_zero _ (by decide), coloringPerm_zero]
  · rw [embShift_val_one _ (by decide), embShift_val_one _ (by decide), coloringPerm_one]
  · rw [embShift_val_two _ (by decide), embShift_val_two _ (by decide),
      coloringPerm_vChain_of_ne (by dsimp only; omega) (by dsimp only; omega)]
  · rw [embShift_val_ge3 _ 0 (by decide), embShift_val_ge3 _ 0 (by decide),
      coloringPerm_vChain_of_ne (by dsimp only; omega) (by dsimp only; omega)]
  · rw [embShift_val_ge3 _ 1 (by decide), embShift_val_ge3 _ 2 (by decide),
      coloringPerm_vChain_eq_left (by dsimp only; omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  · rw [embShift_val_ge3 _ 2 (by decide), embShift_val_ge3 _ 1 (by decide),
      coloringPerm_vChain_eq_right (by dsimp only; omega)]
    congr 1; apply Fin.ext; dsimp only; omega

private lemma shiftRestTris_fixed_transposition {n : ℕ} (i : Fin (n - 1)) (hi : 1 ≤ i.1)
    (t : OrientedTriangle (Fin (n + 3))) :
    t ∈ shiftRestTris n i.1 2 ↔
      mapOrientedTriangle (coloringPerm n (TauCeti.BraidGroup.transposition i)).symm t ∈
        shiftRestTris n i.1 2 := by
  let φ := coloringPerm n (TauCeti.BraidGroup.transposition i)
  have hfix : ∀ t₀ ∈ shiftRestTris n i.1 2, mapOrientedTriangle φ t₀ = t₀ ∧
      mapOrientedTriangle φ.symm t₀ = t₀ := by
    intro t₀ ht₀
    simp only [shiftRestTris_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at ht₀
    obtain ⟨idx, hout, rfl⟩ := ht₀
    have h_eq : mapOrientedTriangle φ (stdBaseTriAt n idx) = stdBaseTriAt n idx := by
      rcases idx with ⟨⟩ | j | j
      · rw [stdBaseTriAt_inl, mapOrientedTriangle_mk]
        refine mk_congr_tri (coloringPerm_zero n _) (coloringPerm_one n _) ?_
        exact coloringPerm_vChain_of_ne (by simp; omega) (by simp)
      · simp only [shiftRestPred_inr_inl, decide_eq_true_eq] at hout
        dsimp only [stdBaseTriAt_inr_inl]; rw [mapOrientedTriangle_mk]
        refine mk_congr_tri (coloringPerm_zero n _) ?_ ?_
        · exact coloringPerm_vChain_of_ne (by simp; omega) (by simp; omega)
        · exact coloringPerm_vChain_of_ne (by simp; omega) (by simp; omega)
      · simp only [shiftRestPred_inr_inr, decide_eq_true_eq] at hout
        dsimp only [stdBaseTriAt_inr_inr]; rw [mapOrientedTriangle_mk]
        refine mk_congr_tri (coloringPerm_one n _) ?_ ?_
        · exact coloringPerm_vChain_of_ne (by simp; omega) (by simp; omega)
        · exact coloringPerm_vChain_of_ne (by simp; omega) (by simp; omega)
    exact ⟨h_eq, by simpa [φ, coloringPerm_symm, transposition_inv_eq] using h_eq⟩
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [(hfix t ht).2]; exact ht
  · have h1 := (hfix _ ht).1
    have h2 : mapOrientedTriangle φ (mapOrientedTriangle φ.symm t) = t :=
      (mapOrientedTriangleEquiv φ).right_inv t
    rw [h2.symm.trans h1]; exact ht

/-- Verified `GlobalQuadTrace` for the elementary braid generator $\sigma_i$. -/
noncomputable def elemTrace (n : ℕ) (i : Fin (n - 1)) :
    GlobalQuadTrace (stdBaseFlipTriangulation n) (elemQuads n i)
      (mapPermFlipTriangulation (TauCeti.BraidGroup.transposition i)⁻¹
        (stdBaseFlipTriangulation n)) := by
  unfold elemQuads
  split_ifs with hi
  · have hk : 2 ≤ n := by have := i.2; omega
    have hok := elem0_eval_ok
    rcases hev : evalPatchWalk (forbInit 2) (initPatchTris 2) elem0QuadsLoc with _ | P_end
    · simp [hev] at hok
    · simp only [hev] at hok
      have hex := liftPatchWalk (embInit_isPatchState n 2 hk) elem0QuadsLoc hev
      let H_end := hex.choose
      have hs_end := hex.choose_spec.1
      let tr := Classical.choice hex.choose_spec.2
      have hs_target : IsPatchState (embInit n 2 hk) (forbInit 2) (initRestTris n 2)
          (mapPermPatch (Equiv.swap (3 : Fin 5) 4) (initPatchTris 2))
          (mapPermFlipTriangulation (TauCeti.BraidGroup.transposition i)⁻¹
            (stdBaseFlipTriangulation n)) := by
        rw [transposition_inv_eq]
        exact (embInit_isPatchState n 2 hk).mapPerm
          (TauCeti.BraidGroup.transposition i) (Equiv.swap (3 : Fin 5) 4)
          (coloringPerm_embInit2 i hi hk)
          (by intro x y; fin_cases x <;> fin_cases y <;> decide)
          (initRestTris_fixed_transposition0 i hi)
      exact tr.castEnd (eq_of_isPatchState_samePatch hs_end hs_target hok)
  · have hi1 : 1 ≤ i.1 := by omega
    have hrk : i.1 + 2 ≤ n := by have := i.2; omega
    have hok := elemPos_eval_ok
    rcases hev : evalPatchWalk (forbShift 2) (shiftPatchTris 2) elemPosQuadsLoc with _ | P_end
    · simp [hev] at hok
    · simp only [hev] at hok
      have hex := liftPatchWalk (embShift_isPatchState n i.1 2 hi1 hrk) elemPosQuadsLoc hev
      let H_end := hex.choose
      have hs_end := hex.choose_spec.1
      let tr := Classical.choice hex.choose_spec.2
      have hs_target : IsPatchState (embShift n i.1 2 hi1 hrk) (forbShift 2)
          (shiftRestTris n i.1 2)
          (mapPermPatch (Equiv.swap (4 : Fin 6) 5) (shiftPatchTris 2))
          (mapPermFlipTriangulation (TauCeti.BraidGroup.transposition i)⁻¹
            (stdBaseFlipTriangulation n)) := by
        rw [transposition_inv_eq]
        exact (embShift_isPatchState n i.1 2 hi1 hrk).mapPerm
          (TauCeti.BraidGroup.transposition i) (Equiv.swap (4 : Fin 6) 5)
          (coloringPerm_embShift2 i hi1 hrk)
          (by intro x y; fin_cases x <;> fin_cases y <;> decide)
          (shiftRestTris_fixed_transposition i hi1)
      exact tr.castEnd (eq_of_isPatchState_samePatch hs_end hs_target hok)

/-! ### 2. Semidirect Pair Group `FlipBraidPair n` -/

/-- Pair consisting of a strand permutation `perm : Equiv.Perm (Fin n)` and a morphism in
`AbstractFlipGroupoid n (stdOuter n)` from `stdBaseFlipTriangulation n` to its `perm⁻¹`-relabeling,
with the group law matching `ColoredBraidGroupoid` composition (`(f ≫ g).braid = g * f`). -/
@[ext]
structure FlipBraidPair (n : ℕ) where
  /-- Underlying strand permutation. -/
  perm : Equiv.Perm (Fin n)
  /-- Flip-groupoid morphism realizing the half-twist word from the identity coloring. -/
  hom : (⟨stdBaseFlipTriangulation n⟩ : AbstractFlipGroupoid n (stdOuter n)) ⟶
    ⟨mapPermFlipTriangulation perm⁻¹ (stdBaseFlipTriangulation n)⟩

namespace FlipBraidPair

theorem ext_hom {n : ℕ} {x y : FlipBraidPair n} (hp : x.perm = y.perm)
    (hh : x.hom = y.hom ≫ eqToHomFlip (by rw [hp])) : x = y := by
  cases x; cases y
  dsimp only at hp hh
  subst hp
  simpa using hh

theorem hom_eq_of_eq {n : ℕ} {x y : FlipBraidPair n} (h : x = y) :
    x.hom = y.hom ≫ eqToHomFlip (by rw [h]) := by
  subst h; simp

noncomputable instance instOne (n : ℕ) : One (FlipBraidPair n) where
  one := ⟨1, eqToHomFlip (by rw [inv_one, mapPermFlipTriangulation_one])⟩

noncomputable instance instMul (n : ℕ) : Mul (FlipBraidPair n) where
  mul x y := ⟨x.perm * y.perm,
    y.hom ≫ mapPermHom y.perm⁻¹ x.hom ≫
      eqToHomFlip (by rw [mul_inv_rev, mapPermFlipTriangulation_mul])⟩

noncomputable instance instInv (n : ℕ) : Inv (FlipBraidPair n) where
  inv x := ⟨x.perm⁻¹,
    eqToHomFlip (by
        rw [← mapPermFlipTriangulation_mul, mul_inv_cancel, mapPermFlipTriangulation_one]) ≫
      mapPermHom x.perm (Groupoid.inv x.hom) ≫
      eqToHomFlip (by rw [inv_inv])⟩

@[simp] theorem one_perm {n : ℕ} : (1 : FlipBraidPair n).perm = 1 := rfl
@[simp] theorem mul_perm {n : ℕ} (x y : FlipBraidPair n) : (x * y).perm = x.perm * y.perm := rfl
@[simp] theorem inv_perm {n : ℕ} (x : FlipBraidPair n) : x⁻¹.perm = x.perm⁻¹ := rfl

theorem one_hom {n : ℕ} :
    (1 : FlipBraidPair n).hom =
      eqToHomFlip (by rw [one_perm, inv_one, mapPermFlipTriangulation_one]) := rfl

theorem mul_hom {n : ℕ} (x y : FlipBraidPair n) :
    (x * y).hom =
      y.hom ≫ mapPermHom y.perm⁻¹ x.hom ≫
        eqToHomFlip (by rw [mul_perm, mul_inv_rev, mapPermFlipTriangulation_mul]) := rfl

theorem inv_hom {n : ℕ} (x : FlipBraidPair n) :
    x⁻¹.hom =
      eqToHomFlip (by
          rw [← mapPermFlipTriangulation_mul, mul_inv_cancel, mapPermFlipTriangulation_one]) ≫
        mapPermHom x.perm (Groupoid.inv x.hom) ≫
        eqToHomFlip (by rw [inv_perm, inv_inv]) := rfl

private lemma mul_one_hom {n : ℕ} (x : FlipBraidPair n) :
    (x * 1).hom =
      eqToHomFlip (by rw [inv_one, mapPermFlipTriangulation_one]) ≫
        mapPermHom (1 : Equiv.Perm (Fin n))⁻¹ x.hom ≫
        eqToHomFlip (by
          rw [mul_perm, one_perm, mul_one, inv_one, mapPermFlipTriangulation_one]) := rfl

private lemma mul_assoc_rhs_hom {n : ℕ} (x y z : FlipBraidPair n) :
    (x * (y * z)).hom =
      (y * z).hom ≫ mapPermHom (y.perm * z.perm)⁻¹ x.hom ≫
        eqToHomFlip (by simp only [mul_perm, mul_inv_rev, mapPermFlipTriangulation_mul]) := rfl

noncomputable instance instGroup (n : ℕ) : Group (FlipBraidPair n) where
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  one_mul x := by
    refine ext_hom (one_mul x.perm) ?_
    rw [mul_hom, one_hom, mapPermHom_eqToHomFlip, eqToHomFlip_trans]
  mul_one x := by
    refine ext_hom (mul_one x.perm) ?_
    rw [mul_one_hom, mapPermHom_congr (inv_one : (1 : Equiv.Perm (Fin n))⁻¹ = 1), mapPermHom_one]
    simp only [Category.assoc, eqToHomFlip_trans, eqToHomFlip_trans_assoc]
    rw [eqToHomFlip_self_comp]
  inv_mul_cancel x := by
    refine ext_hom (inv_mul_cancel x.perm) ?_
    rw [mul_hom, inv_hom, one_hom, mapPermHom_comp, mapPermHom_comp,
      mapPermHom_eqToHomFlip, mapPermHom_eqToHomFlip]
    have hmul : mapPermHom x.perm⁻¹ (mapPermHom x.perm (Groupoid.inv x.hom)) =
        eqToHomFlip (by
            rw [← mapPermFlipTriangulation_mul, inv_mul_cancel, mapPermFlipTriangulation_one]) ≫
          Groupoid.inv x.hom ≫
          eqToHomFlip (by
            rw [← mapPermFlipTriangulation_mul, inv_mul_cancel, mapPermFlipTriangulation_one]) := by
      have hm := mapPermHom_mul x.perm⁻¹ x.perm (Groupoid.inv x.hom)
      rw [mapPermHom_congr (inv_mul_cancel x.perm), mapPermHom_one] at hm
      have lhs_eq := congrArg (fun g ↦
        eqToHomFlip (mapPermFlipTriangulation_mul x.perm⁻¹ x.perm
          (mapPermFlipTriangulation x.perm⁻¹ (stdBaseFlipTriangulation n))).symm ≫ g ≫
        eqToHomFlip (mapPermFlipTriangulation_mul x.perm⁻¹ x.perm
          (stdBaseFlipTriangulation n))) hm
      simp only [Category.assoc, eqToHomFlip_trans, eqToHomFlip_trans_assoc] at lhs_eq
      rw [eqToHomFlip_self_comp, eqToHomFlip_self_id, Category.comp_id] at lhs_eq
      exact lhs_eq.symm
    rw [hmul]
    simp only [Category.assoc, eqToHomFlip_trans, eqToHomFlip_trans_assoc]
    rw [eqToHomFlip_self_comp, ← Category.assoc x.hom, Groupoid.comp_inv, Category.id_comp]
  mul_assoc x y z := by
    refine ext_hom (mul_assoc x.perm y.perm z.perm) ?_
    rw [mul_hom, mul_hom, mul_assoc_rhs_hom, mul_hom, mapPermHom_comp, mapPermHom_comp,
      mapPermHom_eqToHomFlip, mapPermHom_congr (mul_inv_rev y.perm z.perm), mapPermHom_mul]
    simp only [Category.assoc, eqToHomFlip_trans, eqToHomFlip_trans_assoc]
    congr 2
    rw [eqToHomFlip_self_comp]

/-- Projection homomorphism `FlipBraidPair n →* Equiv.Perm (Fin n)`. -/
@[expose] def toPermHom (n : ℕ) : FlipBraidPair n →* Equiv.Perm (Fin n) where
  toFun x := x.perm
  map_one' := rfl
  map_mul' _ _ := rfl

end FlipBraidPair

/-! ### 3. Artin Commutation and Braid Relations in `FlipBraidPair n` -/

/-- Generator image of $\sigma_i$ in `FlipBraidPair n`. -/
@[expose] noncomputable def genPair (n : ℕ) (i : Fin (n - 1)) : FlipBraidPair n :=
  ⟨TauCeti.BraidGroup.transposition i, (elemTrace n i).toHom⟩

theorem genPair_def (n : ℕ) (i : Fin (n - 1)) :
    genPair n i = ⟨TauCeti.BraidGroup.transposition i, (elemTrace n i).toHom⟩ := rfl

@[simp] theorem genPair_perm {n : ℕ} (i : Fin (n - 1)) :
    (genPair n i).perm = TauCeti.BraidGroup.transposition i := rfl

theorem genPair_hom {n : ℕ} (i : Fin (n - 1)) :
    (genPair n i).hom = (elemTrace n i).toHom ≫ eqToHomFlip (by rw [genPair_perm]) :=
  (Category.comp_id (elemTrace n i).toHom).symm.trans
    (congrArg ((elemTrace n i).toHom ≫ ·) (eqToHomFlip_refl _).symm)

private lemma mul_right_genPair_hom {n : ℕ} (x : FlipBraidPair n) (a : Fin (n - 1)) :
    (x * genPair n a).hom =
      (elemTrace n a).toHom ≫
        mapPermHom (TauCeti.BraidGroup.transposition a)⁻¹ x.hom ≫
        eqToHomFlip (by
          rw [FlipBraidPair.mul_perm, genPair_perm, mul_inv_rev,
            mapPermFlipTriangulation_mul]) := rfl

private lemma mul_genPair_hom {n : ℕ} (i j : Fin (n - 1)) :
    (genPair n j * genPair n i).hom =
      (elemTrace n i).toHom ≫
        mapPermHom (TauCeti.BraidGroup.transposition i)⁻¹ (elemTrace n j).toHom ≫
        eqToHomFlip (by
          rw [FlipBraidPair.mul_perm, genPair_perm, genPair_perm, mul_inv_rev,
            mapPermFlipTriangulation_mul]) := rfl

private def sameQuadList {m : ℕ} : List (Quad m) → List (Quad m) → Bool
  | [], [] => true
  | q₁ :: r₁, q₂ :: r₂ => sameQuad q₁ q₂ && sameQuadList r₁ r₂
  | _, _ => false

private lemma forall₂_of_sameQuadList {m : ℕ} :
    ∀ {l₁ l₂ : List (Quad m)}, sameQuadList l₁ l₂ = true →
      List.Forall₂ (fun a b ↦ sameQuad a b = true) l₁ l₂
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
      simp only [sameQuadList, Bool.and_eq_true] at h
      exact .cons h.1 (forall₂_of_sameQuadList h.2)

private lemma reverse_map_mapQuad {m k : ℕ} (emb : Fin m → Fin k) :
    ∀ l : List (Quad m),
      (l.map (mapQuad emb)).reverse.map revQuad = (l.reverse.map revQuad).map (mapQuad emb)
  | [] => rfl
  | q :: rs => by
      simp only [List.map_cons, List.reverse_cons, List.map_append, reverse_map_mapQuad emb rs]
      rfl

private lemma cast_trace_list {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₁ H₂ : FlipTriangulation n outer} {qs₁ qs₂ : List (Quad (n + 3))}
    (hqs : qs₁ = qs₂) (tr : GlobalQuadTrace H₁ qs₁ H₂) :
    ∃ tr' : GlobalQuadTrace H₁ qs₂ H₂, tr'.toHom = tr.toHom := by
  subst hqs; exact ⟨tr, rfl⟩

private lemma eq_toHom_of_loop_id {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₀ H₁ H₂ : FlipTriangulation n outer} {qs₁ qs₂ : List (Quad (n + 3))}
    (tr₁ : GlobalQuadTrace H₀ qs₁ H₁) (tr₂ : GlobalQuadTrace H₀ qs₂ H₂)
    (hend : H₁ = H₂)
    (hloop : (tr₁.append ((tr₂.castEnd hend.symm).reverse)).toHom =
      𝟙 (⟨H₀⟩ : AbstractFlipGroupoid n outer)) :
    tr₁.toHom = tr₂.toHom ≫ eqToHomFlip hend.symm := by
  have h1 := congrArg (· ≫ (tr₂.castEnd hend.symm).toHom) hloop
  rw [Category.id_comp, GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_reverse,
    Category.assoc, Groupoid.inv_comp, Category.comp_id, GlobalQuadTrace.toHom_castEnd] at h1
  exact h1

private lemma eq_toHom_of_patch_homotopy {m n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {emb : Fin m ↪ Fin (n + 3)} {forb : List (Fin m × Fin m)}
    {R : Finset (OrientedTriangle (Fin (n + 3)))}
    {P₀ : List (PatchTri m)} {H₀ H₁ H₂ : FlipTriangulation n outer}
    (hs₀ : IsPatchState emb forb R P₀ H₀)
    {qs₁ qs₂ : List (Quad (n + 3))}
    (tr₁ : GlobalQuadTrace H₀ qs₁ H₁) (tr₂ : GlobalQuadTrace H₀ qs₂ H₂)
    (hend : H₁ = H₂)
    {loc₁ loc₂ q_ref : List (Quad m)} {mvs : List (PatchMove m)}
    (hl₁ : qs₁ = loc₁.map (mapQuad emb))
    (hl₂ : qs₂ = loc₂.map (mapQuad emb))
    (hsame : sameQuadList (loc₁ ++ loc₂.reverse.map revQuad) q_ref = true)
    (hchk : checkHomotopy forb P₀ q_ref mvs = true) :
    tr₁.toHom = tr₂.toHom ≫ eqToHomFlip hend.symm := by
  apply eq_toHom_of_loop_id tr₁ tr₂ hend
  have hlist : qs₁ ++ qs₂.reverse.map revQuad =
      (loc₁ ++ loc₂.reverse.map revQuad).map (mapQuad emb) := by
    rw [hl₁, hl₂, List.map_append, reverse_map_mapQuad]
  obtain ⟨tr_loc, hhom⟩ := cast_trace_list hlist (tr₁.append ((tr₂.castEnd hend.symm).reverse))
  rw [← hhom]
  exact checkHomotopy_sound hs₀ hchk (forall₂_of_sameQuadList hsame) tr_loc

private def comm_0_2_quads : List (Quad 7) :=
  [(1, 5, 4, 3), (0, 1, 3, 4), (5, 0, 4, 3), (1, 2, 6, 5), (5, 6, 0, 3), (3, 1, 5, 6),
   (2, 0, 6, 5), (3, 6, 0, 4), (4, 0, 1, 3), (3, 1, 6, 4), (0, 6, 5, 2), (6, 4, 1, 5),
   (4, 5, 6, 0), (2, 6, 5, 1)]

private def comm_0_2_moves : List (PatchMove 7) :=
  [.square 9 (0, 6, 5, 2) (3, 1, 6, 4), .square 6 (3, 6, 0, 4) (2, 0, 6, 5),
   .square 8 (0, 6, 5, 2) (4, 0, 1, 3), .cancel 7, .square 2 (1, 2, 6, 5) (5, 0, 4, 3),
   .square 5 (3, 6, 0, 4) (3, 1, 5, 6), .pentRev 3 (6, 0, 4, 3, 5),
   .square 5 (4, 0, 1, 3) (3, 1, 5, 6), .pentFwd 6 (3, 1, 5, 6, 4),
   .square 4 (4, 0, 1, 3) (5, 6, 4, 3), .cancel 5, .square 3 (4, 0, 1, 3) (5, 6, 0, 4),
   .square 2 (4, 0, 1, 3) (1, 2, 6, 5), .cancel 1, .square 2 (3, 1, 5, 4) (5, 6, 0, 4),
   .cancel 3, .square 0 (1, 2, 6, 5) (1, 5, 4, 3), .cancel 1, .cancel 0]

private def comm_1_3_quads : List (Quad 8) :=
  [(5, 4, 1, 6), (0, 3, 4, 5), (4, 5, 3, 1), (6, 0, 5, 4), (7, 6, 1, 2), (0, 4, 6, 7),
   (6, 7, 4, 1), (2, 0, 7, 6), (4, 7, 0, 5), (1, 4, 5, 3), (3, 4, 5, 0), (4, 1, 7, 5),
   (6, 2, 0, 7), (1, 6, 7, 5), (7, 0, 5, 6), (6, 1, 2, 7)]

private def comm_1_3_moves : List (PatchMove 8) :=
  [.square 3 (7, 6, 1, 2) (6, 0, 5, 4), .square 7 (4, 7, 0, 5) (2, 0, 7, 6),
   .square 6 (4, 7, 0, 5) (6, 7, 4, 1), .pentRev 4 (7, 0, 5, 4, 6),
   .square 10 (6, 2, 0, 7) (4, 1, 7, 5), .square 9 (6, 2, 0, 7) (3, 4, 5, 0),
   .square 8 (6, 2, 0, 7) (1, 4, 5, 3), .cancel 7, .square 6 (1, 4, 5, 3) (6, 7, 4, 1),
   .square 7 (3, 4, 5, 0) (6, 7, 4, 1), .pentFwd 8 (4, 1, 6, 7, 5),
   .square 5 (1, 4, 5, 3) (6, 7, 5, 4), .square 6 (3, 4, 5, 0) (6, 7, 5, 4), .cancel 7,
   .square 4 (1, 4, 5, 3) (0, 5, 6, 7), .square 3 (1, 4, 5, 3) (7, 6, 1, 2), .cancel 2,
   .square 5 (7, 0, 5, 6) (4, 1, 6, 5), .square 4 (7, 0, 5, 6) (3, 4, 5, 0), .cancel 3,
   .square 1 (7, 6, 1, 2) (0, 3, 4, 5), .cancel 2, .square 0 (1, 2, 7, 6) (5, 4, 1, 6),
   .cancel 1, .cancel 0]

private def braid_0_1_quads : List (Quad 6) :=
  [(1, 5, 4, 3), (0, 1, 3, 4), (4, 3, 5, 0), (5, 3, 1, 2), (3, 5, 0, 4), (3, 5, 4, 1),
   (2, 0, 5, 3), (1, 3, 5, 4), (0, 1, 4, 5), (5, 4, 3, 0), (0, 4, 3, 2), (4, 5, 1, 3),
   (5, 3, 4, 0), (2, 4, 3, 1), (3, 4, 0, 5), (1, 3, 5, 0), (4, 5, 3, 1), (4, 2, 0, 5),
   (1, 4, 5, 3), (5, 0, 3, 4), (4, 1, 2, 5)]

private def braid_0_1_moves : List (PatchMove 6) :=
  [.square 2 (5, 3, 1, 2) (4, 3, 5, 0), .cancel 3, .square 3 (2, 0, 5, 3) (3, 5, 4, 1),
   .cancel 4, .square 3 (0, 1, 4, 5) (2, 0, 5, 3), .pentRev 4 (4, 3, 2, 0, 5),
   .square 7 (2, 4, 3, 1) (5, 3, 4, 0), .cancel 8, .square 9 (4, 2, 0, 5) (4, 5, 3, 1),
   .cancel 10, .square 5 (4, 5, 1, 3) (5, 4, 2, 0), .square 6 (2, 4, 3, 1) (5, 4, 2, 0),
   .square 8 (4, 2, 0, 5) (1, 3, 5, 0), .cancel 7, .square 6 (1, 3, 5, 0) (2, 4, 3, 1),
   .square 7 (5, 0, 3, 4) (2, 4, 3, 1), .pentFwd 5 (1, 3, 4, 5, 0),
   .square 3 (5, 4, 3, 2) (0, 1, 4, 5), .cancel 4, .square 3 (4, 0, 1, 3) (5, 4, 3, 2),
   .pentRev 4 (1, 2, 5, 4, 3), .square 1 (1, 2, 5, 3) (0, 1, 3, 4), .cancel 2,
   .cancel 1, .cancel 0]

private def braid_1_2_quads : List (Quad 7) :=
  [(5, 4, 1, 6), (0, 3, 4, 5), (4, 5, 3, 1), (6, 0, 5, 4), (1, 2, 6, 4), (0, 5, 4, 6),
   (5, 1, 4, 6), (2, 0, 6, 4), (1, 4, 6, 5), (5, 6, 0, 3), (3, 1, 5, 6), (4, 0, 6, 5),
   (4, 2, 0, 5), (1, 4, 5, 6), (5, 0, 6, 4), (2, 5, 4, 1), (4, 5, 0, 6), (6, 3, 1, 4),
   (3, 4, 6, 0), (4, 1, 5, 6), (0, 6, 5, 2), (6, 4, 1, 5), (4, 5, 6, 0), (2, 6, 5, 1)]

private def braid_1_2_moves : List (PatchMove 7) :=
  [.square 3 (1, 2, 6, 4) (6, 0, 5, 4), .cancel 4, .square 13 (4, 5, 0, 6) (2, 5, 4, 1),
   .cancel 12, .square 15 (0, 6, 5, 2) (4, 1, 5, 6), .cancel 16,
   .square 4 (2, 0, 6, 4) (5, 1, 4, 6), .cancel 5, .square 4 (5, 6, 0, 3) (2, 0, 6, 4),
   .square 5 (3, 1, 5, 6) (2, 0, 6, 4), .pentRev 6 (5, 4, 2, 0, 6),
   .square 5 (4, 2, 6, 5) (3, 1, 5, 6), .square 6 (2, 0, 6, 5) (3, 1, 5, 6),
   .square 9 (6, 3, 1, 4) (2, 5, 4, 1), .pentFwd 7 (5, 6, 3, 1, 4),
   .square 8 (2, 5, 4, 1) (5, 6, 3, 4), .square 10 (0, 6, 5, 2) (3, 4, 6, 0),
   .square 9 (0, 6, 5, 2) (5, 6, 3, 4), .pentFwd 10 (3, 4, 5, 6, 0),
   .square 6 (1, 4, 5, 3) (2, 0, 6, 5), .square 8 (0, 6, 5, 2) (4, 1, 2, 5), .cancel 7,
   .square 4 (4, 2, 6, 5) (5, 6, 0, 3), .square 7 (3, 5, 6, 0) (2, 5, 4, 1),
   .square 6 (3, 5, 6, 0) (1, 4, 5, 3), .cancel 5, .square 4 (1, 4, 5, 3) (4, 2, 6, 5),
   .square 7 (2, 6, 5, 1) (3, 4, 5, 0), .pentRev 5 (1, 2, 6, 5, 4),
   .square 2 (1, 2, 6, 4) (4, 5, 3, 1), .cancel 3, .cancel 2,
   .square 0 (0, 3, 4, 5) (5, 4, 1, 6), .cancel 1, .cancel 0]

private lemma mapQuad_comp {a b c : ℕ} (g : Fin b → Fin c) (f : Fin a → Fin b) (q : Quad a) :
    mapQuad g (mapQuad f q) = mapQuad (g ∘ f) q := rfl

private lemma map_mapQuad_comm {a b : ℕ} (φ : Fin b → Fin b) (emb : Fin a → Fin b)
    (π : Fin a → Fin a) (hcomm : φ ∘ emb = emb ∘ π) (l : List (Quad a)) :
    (l.map (mapQuad emb)).map (mapQuad φ) = (l.map (mapQuad π)).map (mapQuad emb) := by
  induction l with
  | nil => rfl
  | cons q rs ih =>
    have hq : mapQuad φ (mapQuad emb q) = mapQuad emb (mapQuad π q) := by
      change mapQuad (φ ∘ emb) q = mapQuad (emb ∘ π) q; rw [hcomm]
    simp only [List.map_cons, hq, ih]

private lemma list_map_eq_self {α : Type*} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.map_cons, h a List.mem_cons_self,
      ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]

private lemma transposition_comm_of_add_two_le {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 2 ≤ j.1) :
    TauCeti.BraidGroup.transposition j * TauCeti.BraidGroup.transposition i =
      TauCeti.BraidGroup.transposition i * TauCeti.BraidGroup.transposition j :=
  TauCeti.BraidGroup.transposition_mul_transposition_comm (Or.inr (by omega))

private lemma embInit_two_comp_embInit {n K : ℕ} (h2 : 2 < K) (hK : K ≤ n)
    {f : Fin 5 → Fin (K + 3)} (hf0 : (f 0).1 = 0) (hf1 : (f 1).1 = 1)
    (hf2 : (f 2).1 = 5) (hf3 : (f 3).1 = 3) (hf4 : (f 4).1 = 4) :
    (embInit n 2 (Nat.le_of_lt (lt_of_lt_of_le h2 hK)) : Fin 5 → Fin (n + 3)) =
      embInit n K hK ∘ f := by
  have h2n : 2 ≤ n := Nat.le_of_lt (lt_of_lt_of_le h2 hK)
  funext x
  change embInit n 2 h2n x = embInit n K hK (f x)
  rcases x with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · exact (embInit_val_zero (hk := h2n) ⟨0, hk⟩ rfl).trans
      (embInit_val_zero (hk := hK) (f 0) (decide_eq_true hf0)).symm
  · exact (embInit_val_one (hk := h2n) ⟨1, hk⟩ rfl).trans
      (embInit_val_one (hk := hK) (f 1) (decide_eq_true hf1)).symm
  · exact (embInit_val_two (hk := h2n) ⟨2, hk⟩ rfl).trans
      (embInit_val_ge3 (hk := hK) (f 2) 2 (decide_eq_true hf2)).symm
  · exact (embInit_val_ge3 (hk := h2n) ⟨3, hk⟩ 0 rfl).trans
      (embInit_val_ge3 (hk := hK) (f 3) 0 (decide_eq_true hf3)).symm
  · exact (embInit_val_ge3 (hk := h2n) ⟨4, hk⟩ 1 rfl).trans
      (embInit_val_ge3 (hk := hK) (f 4) 1 (decide_eq_true hf4)).symm
  · omega

private lemma embShift_two_comp_embInit {n r K : ℕ} (hr : 1 ≤ r) (hrK : r + 2 = K) (hK : K ≤ n)
    {f : Fin 6 → Fin (K + 3)} (hf0 : (f 0).1 = 0) (hf1 : (f 1).1 = 1) (hf2 : (f 2).1 = 2)
    (hf3 : (f 3).1 = r + 2) (hf4 : (f 4).1 = r + 3) (hf5 : (f 5).1 = r + 4) :
    (embShift n r 2 hr (by omega) : Fin 6 → Fin (n + 3)) = embInit n K hK ∘ f := by
  have hr2 : r + 2 ≤ n := by omega
  funext x
  change embShift n r 2 hr hr2 x = embInit n K hK (f x)
  rcases x with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · exact (embShift_val_zero (hr := hr) (hrk := hr2) ⟨0, hk⟩ rfl).trans
      (embInit_val_zero (hk := hK) (f 0) (decide_eq_true hf0)).symm
  · exact (embShift_val_one (hr := hr) (hrk := hr2) ⟨1, hk⟩ rfl).trans
      (embInit_val_one (hk := hK) (f 1) (decide_eq_true hf1)).symm
  · exact (embShift_val_two (hr := hr) (hrk := hr2) ⟨2, hk⟩ rfl).trans
      ((vChain_congr hrK).trans
        (embInit_val_two (hk := hK) (f 2) (decide_eq_true hf2)).symm)
  · have hf3' : (f 3).1 = (r - 1) + 3 := by omega
    exact (embShift_val_ge3 (hr := hr) (hrk := hr2) ⟨3, hk⟩ 0 rfl).trans
      ((vChain_congr (Nat.add_zero _)).trans
        (embInit_val_ge3 (hk := hK) (f 3) (r - 1) (decide_eq_true hf3')).symm)
  · exact (embShift_val_ge3 (hr := hr) (hrk := hr2) ⟨4, hk⟩ 1 rfl).trans
      ((vChain_congr (by dsimp only; omega)).trans
        (embInit_val_ge3 (hk := hK) (f 4) r (decide_eq_true hf4)).symm)
  · have hf5' : (f 5).1 = (r + 1) + 3 := by omega
    exact (embShift_val_ge3 (hr := hr) (hrk := hr2) ⟨5, hk⟩ 2 rfl).trans
      ((vChain_congr (by dsimp only; omega)).trans
        (embInit_val_ge3 (hk := hK) (f 5) (r + 1) (decide_eq_true hf5')).symm)
  · omega

private lemma embShift_two_comp_embShift {n r R K : ℕ} (hr : 1 ≤ r) (hrn : r + 2 ≤ n)
    (hR : 1 ≤ R) (hRK : R + K ≤ n) {f : Fin 6 → Fin (K + 4)}
    (hf0 : (f 0).1 = 0) (hf1 : (f 1).1 = 1)
    (hf2 : ((f 2).1 = 2 ∧ r + 2 = R + K) ∨ (3 ≤ (f 2).1 ∧ R - 1 + ((f 2).1 - 3) = r + 2))
    (hf3 : 3 ≤ (f 3).1 ∧ R - 1 + ((f 3).1 - 3) = r - 1)
    (hf4 : 3 ≤ (f 4).1 ∧ R - 1 + ((f 4).1 - 3) = r)
    (hf5 : 3 ≤ (f 5).1 ∧ R - 1 + ((f 5).1 - 3) = r + 1) :
    (embShift n r 2 hr hrn : Fin 6 → Fin (n + 3)) = embShift n R K hR hRK ∘ f := by
  funext x
  change embShift n r 2 hr hrn x = embShift n R K hR hRK (f x)
  rcases x with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩
  · exact (embShift_val_zero (hr := hr) (hrk := hrn) ⟨0, hk⟩ rfl).trans
      (embShift_val_zero (hr := hR) (hrk := hRK) (f 0) (decide_eq_true hf0)).symm
  · exact (embShift_val_one (hr := hr) (hrk := hrn) ⟨1, hk⟩ rfl).trans
      (embShift_val_one (hr := hR) (hrk := hRK) (f 1) (decide_eq_true hf1)).symm
  · rcases hf2 with ⟨h2, heq⟩ | ⟨h3, heq⟩
    · exact (embShift_val_two (hr := hr) (hrk := hrn) ⟨2, hk⟩ rfl).trans
        ((vChain_congr heq).trans
          (embShift_val_two (hr := hR) (hrk := hRK) (f 2) (decide_eq_true h2)).symm)
    · have hf2' : (f 2).1 = ((f 2).1 - 3) + 3 := by omega
      exact (embShift_val_two (hr := hr) (hrk := hrn) ⟨2, hk⟩ rfl).trans
        ((vChain_congr heq.symm).trans
          (embShift_val_ge3 (hr := hR) (hrk := hRK) (f 2) ((f 2).1 - 3)
            (decide_eq_true hf2')).symm)
  · have hf3' : (f 3).1 = ((f 3).1 - 3) + 3 := by omega
    exact (embShift_val_ge3 (hr := hr) (hrk := hrn) ⟨3, hk⟩ 0 rfl).trans
      ((vChain_congr ((Nat.add_zero _).trans hf3.2.symm)).trans
        (embShift_val_ge3 (hr := hR) (hrk := hRK) (f 3) ((f 3).1 - 3)
          (decide_eq_true hf3')).symm)
  · have hf4' : (f 4).1 = ((f 4).1 - 3) + 3 := by omega
    refine (embShift_val_ge3 (hr := hr) (hrk := hrn) ⟨4, hk⟩ 1 rfl).trans
      ((vChain_congr ?_).trans
        (embShift_val_ge3 (hr := hR) (hrk := hRK) (f 4) ((f 4).1 - 3)
          (decide_eq_true hf4')).symm)
    dsimp only; have := hf4.2; omega
  · have hf5' : (f 5).1 = ((f 5).1 - 3) + 3 := by omega
    refine (embShift_val_ge3 (hr := hr) (hrk := hrn) ⟨5, hk⟩ 2 rfl).trans
      ((vChain_congr ?_).trans
        (embShift_val_ge3 (hr := hR) (hrk := hRK) (f 5) ((f 5).1 - 3)
          (decide_eq_true hf5')).symm)
    dsimp only; have := hf5.2; omega
  · omega

private lemma genPair_comm_far {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 3 ≤ j.1) :
    genPair n j * genPair n i = genPair n i * genPair n j := by
  refine FlipBraidPair.ext_hom (transposition_comm_of_add_two_le (by omega)) ?_
  rw [mul_genPair_hom, mul_genPair_hom]
  let si := TauCeti.BraidGroup.transposition i
  let sj := TauCeti.BraidGroup.transposition j
  let C₁ : Set (Fin (n + 3)) :=
    {vChain n ⟨i.1, by have := i.2; omega⟩, vChain n ⟨i.1 + 1, by have := i.2; omega⟩}
  let A₁ : Set (Fin (n + 3)) :=
    {0, 1} ∪ {x | ∃ r : Fin (n + 1), r.1 ≤ i.1 + 2 ∧ x = vChain n r}
  let C₂ : Set (Fin (n + 3)) :=
    {vChain n ⟨j.1, by have := j.2; omega⟩, vChain n ⟨j.1 + 1, by have := j.2; omega⟩}
  let A₂ : Set (Fin (n + 3)) :=
    {0, 1} ∪ {x | ∃ r : Fin (n + 1), j.1 - 1 ≤ r.1 ∧ r.1 ≤ j.1 + 2 ∧ x = vChain n r}
  have hdisj : Disjoint C₁ A₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with (h0 | h1) | ⟨r, hr1, _, hrx⟩
    · exact vChain_ne_zero n _ h0
    · exact vChain_ne_one n _ h1
    · have := congrArg Fin.val (vChain_injective n hrx); dsimp at this; omega
    · exact vChain_ne_zero n _ h0
    · exact vChain_ne_one n _ h1
    · have := congrArg Fin.val (vChain_injective n hrx); dsimp at this; omega
  have hs₁ : ∀ q ∈ elemQuads n i, QuadSupportedOn C₁ A₁ q := by
    intro q hq
    unfold elemQuads at hq
    split_ifs at hq with hi0
    · have hk : 2 ≤ n := by have := i.2; omega
      simp only [elem0QuadsLoc, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
      have h_inA : ∀ x : Fin 5, embInit n 2 hk x ∈ A₁ := fun x ↦ by
        fin_cases x <;> dsimp only
        · rw [embInit_val_zero _ (by decide)]; exact Or.inl (Or.inl rfl)
        · rw [embInit_val_one _ (by decide)]; exact Or.inl (Or.inr rfl)
        · rw [embInit_val_two _ (by decide)]; exact Or.inr ⟨_, by dsimp only; omega, rfl⟩
        · rw [embInit_val_ge3 _ 0 (by decide)]; exact Or.inr ⟨_, by dsimp only; omega, rfl⟩
        · rw [embInit_val_ge3 _ 1 (by decide)]; exact Or.inr ⟨_, by dsimp only; omega, rfl⟩
      have h3 : embInit n 2 hk 3 ∈ C₁ := by
        left; rw [embInit_val_ge3 _ 0 (by decide)]; congr 1; apply Fin.ext; dsimp only; omega
      have h4 : embInit n 2 hk 4 ∈ C₁ := by
        right; rw [embInit_val_ge3 _ 1 (by decide)]; congr 1; apply Fin.ext; dsimp only; omega
      rcases hq with ⟨q₀, rfl | rfl | rfl, rfl⟩
      · exact ⟨h_inA 1, h_inA 2, h_inA 4, h_inA 3, Or.inr h4, Or.inr h3⟩
      · exact ⟨h_inA 0, h_inA 1, h_inA 3, h_inA 4, Or.inr h3, Or.inr h4⟩
      · exact ⟨h_inA 2, h_inA 0, h_inA 4, h_inA 3, Or.inr h4, Or.inr h3⟩
    · have hi1 : 1 ≤ i.1 := by omega
      have hrk : i.1 + 2 ≤ n := by have := i.2; omega
      simp only [elemPosQuadsLoc, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
      have h_inA : ∀ x : Fin 6, embShift n i.1 2 hi1 hrk x ∈ A₁ := fun x ↦ by
        fin_cases x <;> dsimp only
        · rw [embShift_val_zero _ (by decide)]; exact Or.inl (Or.inl rfl)
        · rw [embShift_val_one _ (by decide)]; exact Or.inl (Or.inr rfl)
        · rw [embShift_val_two _ (by decide)]; exact Or.inr ⟨_, by dsimp only; omega, rfl⟩
        · rw [embShift_val_ge3 _ 0 (by decide)]; exact Or.inr ⟨_, by dsimp only; omega, rfl⟩
        · rw [embShift_val_ge3 _ 1 (by decide)]; exact Or.inr ⟨_, by dsimp only; omega, rfl⟩
        · rw [embShift_val_ge3 _ 2 (by decide)]; exact Or.inr ⟨_, by dsimp only; omega, rfl⟩
      have h4 : embShift n i.1 2 hi1 hrk 4 ∈ C₁ := by
        left; rw [embShift_val_ge3 _ 1 (by decide)]; congr 1; apply Fin.ext; dsimp only; omega
      have h5 : embShift n i.1 2 hi1 hrk 5 ∈ C₁ := by
        right; rw [embShift_val_ge3 _ 2 (by decide)]; congr 1; apply Fin.ext; dsimp only; omega
      rcases hq with ⟨q₀, rfl | rfl | rfl | rfl, rfl⟩
      · exact ⟨h_inA 5, h_inA 4, h_inA 1, h_inA 2, Or.inl h5, Or.inl h4⟩
      · exact ⟨h_inA 0, h_inA 3, h_inA 4, h_inA 5, Or.inr h4, Or.inr h5⟩
      · exact ⟨h_inA 4, h_inA 5, h_inA 3, h_inA 1, Or.inl h4, Or.inl h5⟩
      · exact ⟨h_inA 2, h_inA 0, h_inA 5, h_inA 4, Or.inr h5, Or.inr h4⟩
  have hs₂ : ∀ q ∈ elemQuads n j, QuadSupportedOn C₂ A₂ q := by
    intro q hq
    have hj0 : j.1 ≠ 0 := by omega
    have hj1 : 1 ≤ j.1 := by omega
    have hrkj : j.1 + 2 ≤ n := by have := j.2; omega
    unfold elemQuads at hq
    simp only [hj0, ↓reduceDIte, elemPosQuadsLoc, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    have h_inA : ∀ x : Fin 6, embShift n j.1 2 hj1 hrkj x ∈ A₂ := fun x ↦ by
      fin_cases x <;> dsimp only
      · rw [embShift_val_zero _ (by decide)]; exact Or.inl (Or.inl rfl)
      · rw [embShift_val_one _ (by decide)]; exact Or.inl (Or.inr rfl)
      · rw [embShift_val_two _ (by decide)]
        exact Or.inr ⟨_, by dsimp only; omega, by dsimp only; omega, rfl⟩
      · rw [embShift_val_ge3 _ 0 (by decide)]
        exact Or.inr ⟨_, by dsimp only; omega, by dsimp only; omega, rfl⟩
      · rw [embShift_val_ge3 _ 1 (by decide)]
        exact Or.inr ⟨_, by dsimp only; omega, by dsimp only; omega, rfl⟩
      · rw [embShift_val_ge3 _ 2 (by decide)]
        exact Or.inr ⟨_, by dsimp only; omega, by dsimp only; omega, rfl⟩
    have h4 : embShift n j.1 2 hj1 hrkj 4 ∈ C₂ := by
      left; rw [embShift_val_ge3 _ 1 (by decide)]; congr 1; apply Fin.ext; dsimp only; omega
    have h5 : embShift n j.1 2 hj1 hrkj 5 ∈ C₂ := by
      right; rw [embShift_val_ge3 _ 2 (by decide)]; congr 1; apply Fin.ext; dsimp only; omega
    rcases hq with ⟨q₀, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨h_inA 5, h_inA 4, h_inA 1, h_inA 2, Or.inl h5, Or.inl h4⟩
    · exact ⟨h_inA 0, h_inA 3, h_inA 4, h_inA 5, Or.inr h4, Or.inr h5⟩
    · exact ⟨h_inA 4, h_inA 5, h_inA 3, h_inA 1, Or.inl h4, Or.inl h5⟩
    · exact ⟨h_inA 2, h_inA 0, h_inA 5, h_inA 4, Or.inr h5, Or.inr h4⟩
  have hfix_A1 : ∀ v ∈ A₁, coloringPerm n sj⁻¹ v = v := by
    rintro v ((rfl | rfl) | ⟨r, hr, rfl⟩)
    · exact coloringPerm_zero n _
    · exact coloringPerm_one n _
    · rw [transposition_inv_eq, coloringPerm_transposition_vChain]
      have h0 : r.1 ≠ j.1 := by omega
      have h1 : r.1 ≠ j.1 + 1 := by omega
      simp only [h0, h1, ↓reduceIte]
  have hfix_A2 : ∀ v ∈ A₂, coloringPerm n si⁻¹ v = v := by
    rintro v ((rfl | rfl) | ⟨r, hr1, _, rfl⟩)
    · exact coloringPerm_zero n _
    · exact coloringPerm_one n _
    · rw [transposition_inv_eq, coloringPerm_transposition_vChain]
      have h0 : r.1 ≠ i.1 := by omega
      have h1 : r.1 ≠ i.1 + 1 := by omega
      simp only [h0, h1, ↓reduceIte]
  have hmap_j : (elemQuads n j).map (mapQuad (coloringPerm n si⁻¹)) = elemQuads n j := by
    apply list_map_eq_self; intro q hq
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hs₂ q hq
    exact Prod.ext (hfix_A2 _ h1) (Prod.ext (hfix_A2 _ h2)
      (Prod.ext (hfix_A2 _ h3) (hfix_A2 _ h4)))
  have hmap_i : (elemQuads n i).map (mapQuad (coloringPerm n sj⁻¹)) = elemQuads n i := by
    apply list_map_eq_self; intro q hq
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hs₁ q hq
    exact Prod.ext (hfix_A1 _ h1) (Prod.ext (hfix_A1 _ h2)
      (Prod.ext (hfix_A1 _ h3) (hfix_A1 _ h4)))
  obtain ⟨tr₂', htr₂'⟩ := cast_trace_list hmap_j ((elemTrace n j).mapPerm si⁻¹)
  obtain ⟨tr₁', htr₁'⟩ := cast_trace_list hmap_i ((elemTrace n i).mapPerm sj⁻¹)
  obtain ⟨hend, hcomm⟩ := commute_disjoint_quad_traces hdisj hs₁ hs₂
    (elemTrace n i) tr₂' (elemTrace n j) tr₁'
  rw [GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_append, htr₂', htr₁',
    toHom_mapPerm_eq, toHom_mapPerm_eq] at hcomm
  rw [← Category.assoc, hcomm]; simp only [Category.assoc, eqToHomFlip_trans]; rfl

private lemma genPair_comm_0_2 {n : ℕ} {i j : Fin (n - 1)} (hi : i.1 = 0) (hj : j.1 = 2) :
    genPair n j * genPair n i = genPair n i * genPair n j := by
  have hn : 4 ≤ n := by have := j.2; omega
  have hp_comm := transposition_comm_of_add_two_le (i := i) (j := j) (by omega)
  refine FlipBraidPair.ext_hom hp_comm ?_
  rw [mul_genPair_hom, mul_genPair_hom]
  let si := TauCeti.BraidGroup.transposition i
  let sj := TauCeti.BraidGroup.transposition j
  let emb := embInit n 4 hn
  let f_i : Fin 5 → Fin 7 := ![0, 1, 5, 3, 4]
  let f_j : Fin 6 → Fin 7 := ![0, 1, 2, 4, 5, 6]
  have hemb_i : (embInit n 2 (by omega) : Fin 5 → Fin (n + 3)) = emb ∘ f_i :=
    embInit_two_comp_embInit (by decide) hn rfl rfl rfl rfl rfl
  have hemb_j : (embShift n j.1 2 (by omega) (by omega) : Fin 6 → Fin (n + 3)) = emb ∘ f_j :=
    embShift_two_comp_embInit (by omega) (by omega) hn rfl rfl rfl
      (by simp [f_j]; omega) (by simp [f_j]; omega) (by simp [f_j]; omega)
  have hperm_i : coloringPerm n si⁻¹ ∘ emb = emb ∘ Equiv.swap (3 : Fin 7) 4 :=
    coloringPerm_inv_transposition_comp_embInit hn (by omega) (by simp; omega) (by simp; omega)
  have hperm_j : coloringPerm n sj⁻¹ ∘ emb = emb ∘ Equiv.swap (5 : Fin 7) 6 :=
    coloringPerm_inv_transposition_comp_embInit hn (by omega) (by simp; omega) (by simp; omega)
  have hqi : elemQuads n i = (elem0QuadsLoc.map (mapQuad f_i)).map (mapQuad emb) := by
    unfold elemQuads; simp [hi, List.map_map, mapQuad_comp, hemb_i]
  have hqj : elemQuads n j = (elemPosQuadsLoc.map (mapQuad f_j)).map (mapQuad emb) := by
    have hj0 : j.1 ≠ 0 := by omega
    unfold elemQuads; simp [hj0, List.map_map, mapQuad_comp, hemb_j]
  let tr₁ := (elemTrace n i).append ((elemTrace n j).mapPerm si⁻¹)
  let tr₂ := (elemTrace n j).append ((elemTrace n i).mapPerm sj⁻¹)
  have hend : mapPermFlipTriangulation si⁻¹
      (mapPermFlipTriangulation sj⁻¹ (stdBaseFlipTriangulation n)) =
      mapPermFlipTriangulation sj⁻¹
      (mapPermFlipTriangulation si⁻¹ (stdBaseFlipTriangulation n)) := by
    rw [← mapPermFlipTriangulation_mul, ← mapPermFlipTriangulation_mul,
      transposition_inv_eq, transposition_inv_eq, hp_comm]
  have hl₁ : elemQuads n i ++ (elemQuads n j).map (mapQuad (coloringPerm n si⁻¹)) =
      (elem0QuadsLoc.map (mapQuad f_i) ++
        (elemPosQuadsLoc.map (mapQuad f_j)).map
          (mapQuad (Equiv.swap (3 : Fin 7) 4))).map (mapQuad emb) := by
    rw [hqi, hqj, map_mapQuad_comm _ _ _ hperm_i, List.map_append]
  have hl₂ : elemQuads n j ++ (elemQuads n i).map (mapQuad (coloringPerm n sj⁻¹)) =
      (elemPosQuadsLoc.map (mapQuad f_j) ++
        (elem0QuadsLoc.map (mapQuad f_i)).map
          (mapQuad (Equiv.swap (5 : Fin 7) 6))).map (mapQuad emb) := by
    rw [hqi, hqj, map_mapQuad_comm _ _ _ hperm_j, List.map_append]
  have hhom := eq_toHom_of_patch_homotopy (embInit_isPatchState n 4 hn) tr₁ tr₂ hend
    hl₁ hl₂ (q_ref := comm_0_2_quads) (mvs := comm_0_2_moves) (by decide) (by decide)
  rw [GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_append,
    toHom_mapPerm_eq, toHom_mapPerm_eq] at hhom
  rw [← Category.assoc, hhom]; simp only [Category.assoc, eqToHomFlip_trans]; rfl

private lemma genPair_comm_pos_2 {n : ℕ} {i j : Fin (n - 1)} (hi : 1 ≤ i.1)
    (hj : j.1 = i.1 + 2) :
    genPair n j * genPair n i = genPair n i * genPair n j := by
  have hn : i.1 + 4 ≤ n := by have := j.2; omega
  have hp_comm := transposition_comm_of_add_two_le (i := i) (j := j) (by omega)
  refine FlipBraidPair.ext_hom hp_comm ?_
  rw [mul_genPair_hom, mul_genPair_hom]
  let si := TauCeti.BraidGroup.transposition i
  let sj := TauCeti.BraidGroup.transposition j
  let emb := embShift n i.1 4 hi hn
  let f_i : Fin 6 → Fin 8 := ![0, 1, 6, 3, 4, 5]
  let f_j : Fin 6 → Fin 8 := ![0, 1, 2, 5, 6, 7]
  have hemb_i : (embShift n i.1 2 hi (by omega) : Fin 6 → Fin (n + 3)) = emb ∘ f_i :=
    embShift_two_comp_embShift hi (by omega) hi hn rfl rfl
      (Or.inr ⟨by decide, by simp [f_i]; omega⟩) ⟨by decide, by simp [f_i]⟩
      ⟨by decide, by simp [f_i]; omega⟩ ⟨by decide, by simp [f_i]; omega⟩
  have hemb_j : (embShift n j.1 2 (by omega) (by omega) : Fin 6 → Fin (n + 3)) = emb ∘ f_j :=
    embShift_two_comp_embShift (by omega) (by omega) hi hn rfl rfl
      (Or.inl ⟨rfl, by omega⟩) ⟨by decide, by simp [f_j]; omega⟩
      ⟨by decide, by simp [f_j]; omega⟩ ⟨by decide, by simp [f_j]; omega⟩
  have hperm_i : coloringPerm n si⁻¹ ∘ emb = emb ∘ Equiv.swap (4 : Fin 8) 5 :=
    coloringPerm_inv_transposition_comp_embShift hi hn (by omega) (by omega)
      (by simp; omega) (by simp; omega)
  have hperm_j : coloringPerm n sj⁻¹ ∘ emb = emb ∘ Equiv.swap (6 : Fin 8) 7 :=
    coloringPerm_inv_transposition_comp_embShift hi hn (by omega) (by omega)
      (by simp; omega) (by simp; omega)
  have hi0 : i.1 ≠ 0 := by omega
  have hj0 : j.1 ≠ 0 := by omega
  have hqi : elemQuads n i = (elemPosQuadsLoc.map (mapQuad f_i)).map (mapQuad emb) := by
    unfold elemQuads; simp [hi0, List.map_map, mapQuad_comp, hemb_i]
  have hqj : elemQuads n j = (elemPosQuadsLoc.map (mapQuad f_j)).map (mapQuad emb) := by
    unfold elemQuads; simp [hj0, List.map_map, mapQuad_comp, hemb_j]
  let tr₁ := (elemTrace n i).append ((elemTrace n j).mapPerm si⁻¹)
  let tr₂ := (elemTrace n j).append ((elemTrace n i).mapPerm sj⁻¹)
  have hend : mapPermFlipTriangulation si⁻¹
      (mapPermFlipTriangulation sj⁻¹ (stdBaseFlipTriangulation n)) =
      mapPermFlipTriangulation sj⁻¹
      (mapPermFlipTriangulation si⁻¹ (stdBaseFlipTriangulation n)) := by
    rw [← mapPermFlipTriangulation_mul, ← mapPermFlipTriangulation_mul,
      transposition_inv_eq, transposition_inv_eq, hp_comm]
  have hl₁ : elemQuads n i ++ (elemQuads n j).map (mapQuad (coloringPerm n si⁻¹)) =
      (elemPosQuadsLoc.map (mapQuad f_i) ++
        (elemPosQuadsLoc.map (mapQuad f_j)).map
          (mapQuad (Equiv.swap (4 : Fin 8) 5))).map (mapQuad emb) := by
    rw [hqi, hqj, map_mapQuad_comm _ _ _ hperm_i, List.map_append]
  have hl₂ : elemQuads n j ++ (elemQuads n i).map (mapQuad (coloringPerm n sj⁻¹)) =
      (elemPosQuadsLoc.map (mapQuad f_j) ++
        (elemPosQuadsLoc.map (mapQuad f_i)).map
          (mapQuad (Equiv.swap (6 : Fin 8) 7))).map (mapQuad emb) := by
    rw [hqi, hqj, map_mapQuad_comm _ _ _ hperm_j, List.map_append]
  have hhom := eq_toHom_of_patch_homotopy (embShift_isPatchState n i.1 4 hi hn) tr₁ tr₂ hend
    hl₁ hl₂ (q_ref := comm_1_3_quads) (mvs := comm_1_3_moves) (by decide) (by decide)
  rw [GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_append,
    toHom_mapPerm_eq, toHom_mapPerm_eq] at hhom
  rw [← Category.assoc, hhom]
  simp only [Category.assoc, eqToHomFlip_trans]
  rfl

private lemma triple_mul_hom_eq {n : ℕ} (a b : Fin (n - 1)) :
    ((genPair n a * genPair n b) * genPair n a).hom =
      (((elemTrace n a).append
          ((elemTrace n b).mapPerm (TauCeti.BraidGroup.transposition a)⁻¹)).append
        (((elemTrace n a).mapPerm (TauCeti.BraidGroup.transposition b)⁻¹).mapPerm
          (TauCeti.BraidGroup.transposition a)⁻¹)).toHom ≫
      eqToHomFlip (by
        simp only [FlipBraidPair.mul_perm, genPair_perm, mul_inv_rev,
          mapPermFlipTriangulation_mul]) := by
  rw [mul_right_genPair_hom, mul_genPair_hom, mapPermHom_comp, mapPermHom_comp,
    mapPermHom_eqToHomFlip, GlobalQuadTrace.toHom_append, GlobalQuadTrace.toHom_append,
    toHom_mapPerm_eq, toHom_mapPerm_eq, toHom_mapPerm_eq]
  simp only [Category.assoc, eqToHomFlip_trans]

private lemma genPair_braid_0_1 {n : ℕ} {i j : Fin (n - 1)} (hi : i.1 = 0) (hj : j.1 = 1) :
    genPair n i * genPair n j * genPair n i = genPair n j * genPair n i * genPair n j := by
  have hn : 3 ≤ n := by have := j.2; omega
  have hp_br : TauCeti.BraidGroup.transposition i * TauCeti.BraidGroup.transposition j *
      TauCeti.BraidGroup.transposition i =
      TauCeti.BraidGroup.transposition j * TauCeti.BraidGroup.transposition i *
      TauCeti.BraidGroup.transposition j :=
    TauCeti.BraidGroup.transposition_braid (Or.inl (by omega))
  refine FlipBraidPair.ext_hom hp_br ?_
  rw [triple_mul_hom_eq i j, triple_mul_hom_eq j i]
  let si := (TauCeti.BraidGroup.transposition i)⁻¹
  let sj := (TauCeti.BraidGroup.transposition j)⁻¹
  let emb := embInit n 3 hn
  let f_i : Fin 5 → Fin 6 := ![0, 1, 5, 3, 4]
  have hemb_i : (embInit n 2 (by omega) : Fin 5 → Fin (n + 3)) = emb ∘ f_i :=
    embInit_two_comp_embInit (by decide) hn rfl rfl rfl rfl rfl
  have hemb_j : (embShift n j.1 2 (by omega) (by omega) : Fin 6 → Fin (n + 3)) = emb :=
    embShift_two_comp_embInit (f := id) (by omega) (by omega) hn rfl rfl rfl
      (by simp; omega) (by simp; omega) (by simp; omega)
  have hperm_i : coloringPerm n si ∘ emb = emb ∘ Equiv.swap (3 : Fin 6) 4 :=
    coloringPerm_inv_transposition_comp_embInit hn (by omega) (by simp; omega) (by simp; omega)
  have hperm_j : coloringPerm n sj ∘ emb = emb ∘ Equiv.swap (4 : Fin 6) 5 :=
    coloringPerm_inv_transposition_comp_embInit hn (by omega) (by simp; omega) (by simp; omega)
  have hqi : elemQuads n i = (elem0QuadsLoc.map (mapQuad f_i)).map (mapQuad emb) := by
    unfold elemQuads; simp [hi, List.map_map, mapQuad_comp, hemb_i]
  have hqj : elemQuads n j = elemPosQuadsLoc.map (mapQuad emb) := by
    have hj0 : j.1 ≠ 0 := by omega
    unfold elemQuads; simp [hj0, hemb_j]
  let tr₁ := ((elemTrace n i).append ((elemTrace n j).mapPerm si)).append
    (((elemTrace n i).mapPerm sj).mapPerm si)
  let tr₂ := ((elemTrace n j).append ((elemTrace n i).mapPerm sj)).append
    (((elemTrace n j).mapPerm si).mapPerm sj)
  have hend : mapPermFlipTriangulation si (mapPermFlipTriangulation sj
      (mapPermFlipTriangulation si (stdBaseFlipTriangulation n))) =
      mapPermFlipTriangulation sj (mapPermFlipTriangulation si
      (mapPermFlipTriangulation sj (stdBaseFlipTriangulation n))) := by
    simp only [← mapPermFlipTriangulation_mul, si, sj, transposition_inv_eq, ← mul_assoc, hp_br]
  let sw_i := Equiv.swap (3 : Fin 6) 4
  let sw_j := Equiv.swap (4 : Fin 6) 5
  have hl₁ : (elemQuads n i ++ (elemQuads n j).map (mapQuad (coloringPerm n si))) ++
      ((elemQuads n i).map (mapQuad (coloringPerm n sj))).map (mapQuad (coloringPerm n si)) =
      ((elem0QuadsLoc.map (mapQuad f_i) ++ elemPosQuadsLoc.map (mapQuad sw_i)) ++
        ((elem0QuadsLoc.map (mapQuad f_i)).map (mapQuad sw_j)).map
          (mapQuad sw_i)).map (mapQuad emb) := by
    rw [hqi, hqj, map_mapQuad_comm _ _ _ hperm_i, map_mapQuad_comm _ _ _ hperm_j,
      map_mapQuad_comm _ _ _ hperm_i, List.map_append, List.map_append]
  have hl₂ : (elemQuads n j ++ (elemQuads n i).map (mapQuad (coloringPerm n sj))) ++
      ((elemQuads n j).map (mapQuad (coloringPerm n si))).map (mapQuad (coloringPerm n sj)) =
      ((elemPosQuadsLoc ++ (elem0QuadsLoc.map (mapQuad f_i)).map (mapQuad sw_j)) ++
        (elemPosQuadsLoc.map (mapQuad sw_i)).map
          (mapQuad sw_j)).map (mapQuad emb) := by
    rw [hqi, hqj, map_mapQuad_comm _ _ _ hperm_j, map_mapQuad_comm _ _ _ hperm_i,
      map_mapQuad_comm _ _ _ hperm_j, List.map_append, List.map_append]
  have hhom := eq_toHom_of_patch_homotopy (embInit_isPatchState n 3 hn) tr₁ tr₂ hend
    hl₁ hl₂ (q_ref := braid_0_1_quads) (mvs := braid_0_1_moves) (by decide) (by decide)
  rw [hhom]
  simp only [Category.assoc, eqToHomFlip_trans]
  rfl

private lemma genPair_braid_pos {n : ℕ} {i j : Fin (n - 1)} (hi : 1 ≤ i.1) (hj : j.1 = i.1 + 1) :
    genPair n i * genPair n j * genPair n i = genPair n j * genPair n i * genPair n j := by
  have hn : i.1 + 3 ≤ n := by have := j.2; omega
  have hp_br : TauCeti.BraidGroup.transposition i * TauCeti.BraidGroup.transposition j *
      TauCeti.BraidGroup.transposition i =
      TauCeti.BraidGroup.transposition j * TauCeti.BraidGroup.transposition i *
      TauCeti.BraidGroup.transposition j :=
    TauCeti.BraidGroup.transposition_braid (Or.inl (by omega))
  refine FlipBraidPair.ext_hom hp_br ?_
  rw [triple_mul_hom_eq i j, triple_mul_hom_eq j i]
  let si := (TauCeti.BraidGroup.transposition i)⁻¹
  let sj := (TauCeti.BraidGroup.transposition j)⁻¹
  let emb := embShift n i.1 3 hi hn
  let f_i : Fin 6 → Fin 7 := ![0, 1, 6, 3, 4, 5]
  let f_j : Fin 6 → Fin 7 := ![0, 1, 2, 4, 5, 6]
  have hemb_i : (embShift n i.1 2 hi (by omega) : Fin 6 → Fin (n + 3)) = emb ∘ f_i :=
    embShift_two_comp_embShift hi (by omega) hi hn rfl rfl
      (Or.inr ⟨by decide, by simp [f_i]; omega⟩) ⟨by decide, by simp [f_i]⟩
      ⟨by decide, by simp [f_i]; omega⟩ ⟨by decide, by simp [f_i]; omega⟩
  have hemb_j : (embShift n j.1 2 (by omega) (by omega) : Fin 6 → Fin (n + 3)) = emb ∘ f_j :=
    embShift_two_comp_embShift (by omega) (by omega) hi hn rfl rfl
      (Or.inl ⟨rfl, by omega⟩) ⟨by decide, by simp [f_j]; omega⟩
      ⟨by decide, by simp [f_j]; omega⟩ ⟨by decide, by simp [f_j]; omega⟩
  have hperm_i : coloringPerm n si ∘ emb = emb ∘ Equiv.swap (4 : Fin 7) 5 :=
    coloringPerm_inv_transposition_comp_embShift hi hn (by omega) (by omega)
      (by simp; omega) (by simp; omega)
  have hperm_j : coloringPerm n sj ∘ emb = emb ∘ Equiv.swap (5 : Fin 7) 6 :=
    coloringPerm_inv_transposition_comp_embShift hi hn (by omega) (by omega)
      (by simp; omega) (by simp; omega)
  have hi0 : i.1 ≠ 0 := by omega
  have hj0 : j.1 ≠ 0 := by omega
  have hqi : elemQuads n i = (elemPosQuadsLoc.map (mapQuad f_i)).map (mapQuad emb) := by
    unfold elemQuads; simp [hi0, List.map_map, mapQuad_comp, hemb_i]
  have hqj : elemQuads n j = (elemPosQuadsLoc.map (mapQuad f_j)).map (mapQuad emb) := by
    unfold elemQuads; simp [hj0, List.map_map, mapQuad_comp, hemb_j]
  let tr₁ := ((elemTrace n i).append ((elemTrace n j).mapPerm si)).append
    (((elemTrace n i).mapPerm sj).mapPerm si)
  let tr₂ := ((elemTrace n j).append ((elemTrace n i).mapPerm sj)).append
    (((elemTrace n j).mapPerm si).mapPerm sj)
  have hend : mapPermFlipTriangulation si (mapPermFlipTriangulation sj
      (mapPermFlipTriangulation si (stdBaseFlipTriangulation n))) =
      mapPermFlipTriangulation sj (mapPermFlipTriangulation si
      (mapPermFlipTriangulation sj (stdBaseFlipTriangulation n))) := by
    simp only [← mapPermFlipTriangulation_mul, si, sj, transposition_inv_eq, ← mul_assoc, hp_br]
  let sw_i := Equiv.swap (4 : Fin 7) 5
  let sw_j := Equiv.swap (5 : Fin 7) 6
  have hl₁ : (elemQuads n i ++ (elemQuads n j).map (mapQuad (coloringPerm n si))) ++
      ((elemQuads n i).map (mapQuad (coloringPerm n sj))).map (mapQuad (coloringPerm n si)) =
      (((elemPosQuadsLoc.map (mapQuad f_i)) ++
        (elemPosQuadsLoc.map (mapQuad f_j)).map (mapQuad sw_i)) ++
        (((elemPosQuadsLoc.map (mapQuad f_i)).map (mapQuad sw_j)).map
          (mapQuad sw_i))).map (mapQuad emb) := by
    rw [hqi, hqj, map_mapQuad_comm _ _ _ hperm_i, map_mapQuad_comm _ _ _ hperm_j,
      map_mapQuad_comm _ _ _ hperm_i, List.map_append, List.map_append]
  have hl₂ : (elemQuads n j ++ (elemQuads n i).map (mapQuad (coloringPerm n sj))) ++
      ((elemQuads n j).map (mapQuad (coloringPerm n si))).map (mapQuad (coloringPerm n sj)) =
      (((elemPosQuadsLoc.map (mapQuad f_j)) ++
        (elemPosQuadsLoc.map (mapQuad f_i)).map (mapQuad sw_j)) ++
        (((elemPosQuadsLoc.map (mapQuad f_j)).map (mapQuad sw_i)).map
          (mapQuad sw_j))).map (mapQuad emb) := by
    rw [hqi, hqj, map_mapQuad_comm _ _ _ hperm_j, map_mapQuad_comm _ _ _ hperm_i,
      map_mapQuad_comm _ _ _ hperm_j, List.map_append, List.map_append]
  have hhom := eq_toHom_of_patch_homotopy (embShift_isPatchState n i.1 3 hi hn) tr₁ tr₂ hend
    hl₁ hl₂ (q_ref := braid_1_2_quads) (mvs := braid_1_2_moves) (by decide) (by decide)
  rw [hhom]
  simp only [Category.assoc, eqToHomFlip_trans]
  rfl

theorem genPair_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    genPair n i * genPair n j = genPair n j * genPair n i := by
  have h_ord : ∀ {a b : Fin (n - 1)}, a.1 + 2 ≤ b.1 →
      genPair n a * genPair n b = genPair n b * genPair n a := by
    intro a b hab
    by_cases h3 : a.1 + 3 ≤ b.1
    · exact (genPair_comm_far h3).symm
    · have hb : b.1 = a.1 + 2 := by omega
      by_cases ha0 : a.1 = 0
      · exact (genPair_comm_0_2 ha0 (by omega)).symm
      · exact (genPair_comm_pos_2 (by omega) hb).symm
  rcases h with hij | hji
  · exact h_ord hij
  · exact (h_ord hji).symm

theorem genPair_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    genPair n i * genPair n j * genPair n i = genPair n j * genPair n i * genPair n j := by
  have h_ord : ∀ {a b : Fin (n - 1)}, a.1 + 1 = b.1 →
      genPair n a * genPair n b * genPair n a = genPair n b * genPair n a * genPair n b := by
    intro a b hab
    by_cases ha0 : a.1 = 0
    · exact genPair_braid_0_1 ha0 (by omega)
    · exact genPair_braid_pos (by omega) hab.symm
  rcases h with hij | hji
  · exact h_ord hij
  · exact (h_ord hji).symm

/-- Group homomorphism `BraidGroup n →* FlipBraidPair n` induced by `genPair n` via the Artin
presentation (`TauCeti.BraidGroup.lift`). -/
noncomputable def braidToFlipPair (n : ℕ) : TauCeti.BraidGroup n →* FlipBraidPair n :=
  TauCeti.BraidGroup.lift (genPair n) (fun h ↦ genPair_comm h) (fun h ↦ genPair_braid h)

@[simp] theorem braidToFlipPair_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidToFlipPair n (TauCeti.BraidGroup.sigma i) = genPair n i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

@[simp] theorem braidToFlipPair_perm (n : ℕ) (b : TauCeti.BraidGroup n) :
    (braidToFlipPair n b).perm = TauCeti.BraidGroup.permHom n b := by
  have heq : (FlipBraidPair.toPermHom n).comp (braidToFlipPair n) =
      TauCeti.BraidGroup.permHom n :=
    TauCeti.BraidGroup.hom_ext fun i ↦ by
      simp [FlipBraidPair.toPermHom, braidToFlipPair_sigma, genPair]
  exact DFunLike.congr_fun heq b

/-! ### 4. Theorem 2.1 and Composite Matrix Representations of `ColB(n)` -/

/-- **Theorem 2.1** for `stdOuter n` (`theo:col_braids_repr`, `main-en.tex` L264--266):
groupoid functor $\mathrm{ColB}(n) \to \overset{abc}{\mathcal{G}}^4_{n+3}$ sending each coloring
$c$ to `baseFlipTriangulation n c` and each colored braid morphism to the flip-groupoid word
generated by its elementary half-twists (`eq:group_map`). -/
@[expose] noncomputable def colBraidToFlipGroupoidStd (n : ℕ) :
    ColoredBraidGroupoid n ⥤ AbstractFlipGroupoid n (stdOuter n) where
  obj c := ⟨baseFlipTriangulation n c⟩
  map {c₁ c₂} f :=
    eqToHomFlip (baseFlipTriangulation_def n c₁) ≫
      mapPermHom c₁.coloring (braidToFlipPair n f.braid).hom ≫
      eqToHomFlip (by
        rw [baseFlipTriangulation_def, f.coloring_eq, ← braidToFlipPair_perm,
          mapPermFlipTriangulation_mul])
  map_id c := by
    have hid : braidToFlipPair n (𝟙 c : c ⟶ c).braid = 1 := by
      rw [ColoredBraidGroupoid.id_braid, map_one]
    have h1 := FlipBraidPair.hom_eq_of_eq hid
    rw [h1, FlipBraidPair.one_hom, eqToHomFlip_trans, mapPermHom_eqToHomFlip,
      eqToHomFlip_trans_assoc, eqToHomFlip_trans, eqToHomFlip_self_id]
  map_comp {c₁ c₂ c₃} f g := by
    have hcomp : braidToFlipPair n (f ≫ g).braid =
        braidToFlipPair n g.braid * braidToFlipPair n f.braid := by
      rw [ColoredBraidGroupoid.comp_braid, map_mul]
    have hm := FlipBraidPair.hom_eq_of_eq hcomp
    have hc2 : c₁.coloring * (braidToFlipPair n f.braid).perm⁻¹ = c₂.coloring := by
      rw [braidToFlipPair_perm]; exact f.coloring_eq.symm
    have hinner : mapPermHom c₁.coloring
        (mapPermHom (braidToFlipPair n f.braid).perm⁻¹ (braidToFlipPair n g.braid).hom) =
        eqToHomFlip (by rw [← mapPermFlipTriangulation_mul, hc2]) ≫
          mapPermHom c₂.coloring (braidToFlipPair n g.braid).hom ≫
          eqToHomFlip (by rw [← hc2, mapPermFlipTriangulation_mul]) := by
      have hmul_g := mapPermHom_mul c₁.coloring
        (braidToFlipPair n f.braid).perm⁻¹ (braidToFlipPair n g.braid).hom
      rw [mapPermHom_congr hc2] at hmul_g
      have lhs_eq := congrArg (fun k ↦
        eqToHomFlip (mapPermFlipTriangulation_mul c₁.coloring
          (braidToFlipPair n f.braid).perm⁻¹ (stdBaseFlipTriangulation n)).symm ≫ k ≫
        eqToHomFlip (mapPermFlipTriangulation_mul c₁.coloring
          (braidToFlipPair n f.braid).perm⁻¹
          (mapPermFlipTriangulation (braidToFlipPair n g.braid).perm⁻¹
            (stdBaseFlipTriangulation n)))) hmul_g
      simp only [Category.assoc, eqToHomFlip_trans, eqToHomFlip_trans_assoc] at lhs_eq
      rw [eqToHomFlip_self_comp, eqToHomFlip_self_id, Category.comp_id] at lhs_eq
      exact lhs_eq.symm
    rw [hm, FlipBraidPair.mul_hom, mapPermHom_comp, mapPermHom_comp, mapPermHom_comp,
      mapPermHom_eqToHomFlip, mapPermHom_eqToHomFlip, hinner]
    simp only [Category.assoc, eqToHomFlip_trans, eqToHomFlip_trans_assoc]

@[simp] theorem colBraidToFlipGroupoidStd_obj (n : ℕ) (c : ColoredBraidGroupoid n) :
    (colBraidToFlipGroupoidStd n).obj c = ⟨baseFlipTriangulation n c⟩ := rfl

theorem colBraidToFlipGroupoidStd_map {n : ℕ} {c₁ c₂ : ColoredBraidGroupoid n} (f : c₁ ⟶ c₂) :
    (colBraidToFlipGroupoidStd n).map f =
      eqToHomFlip (baseFlipTriangulation_def n c₁) ≫
        mapPermHom c₁.coloring (braidToFlipPair n f.braid).hom ≫
        eqToHomFlip (by
          rw [baseFlipTriangulation, f.coloring_eq, ← braidToFlipPair_perm,
            mapPermFlipTriangulation_mul]) := rfl

theorem colBraidToFlipGroupoidStd_map_gen (n : ℕ) (c : ColoredBraidGroupoid n)
    (i : Fin (n - 1)) :
    (colBraidToFlipGroupoidStd n).map (ColoredBraidGroupoid.gen c i) =
      eqToHomFlip (baseFlipTriangulation_def n c) ≫
        mapPermHom c.coloring (elemTrace n i).toHom ≫
        eqToHomFlip (by
          rw [baseFlipTriangulation, mapPermFlipTriangulation_mul, transposition_inv_eq]) := by
  rw [colBraidToFlipGroupoidStd_map]
  have hgen : braidToFlipPair n (ColoredBraidGroupoid.gen c i).braid = genPair n i := by
    rw [ColoredBraidGroupoid.gen_braid, braidToFlipPair_sigma]
  have h1 := FlipBraidPair.hom_eq_of_eq hgen
  rw [h1, genPair_hom, mapPermHom_comp, mapPermHom_comp,
    mapPermHom_eqToHomFlip, mapPermHom_eqToHomFlip]
  simp only [Category.assoc, eqToHomFlip_trans]; rfl

/-- **Theorem 2.1** (`theo:col_braids_repr`, `main-en.tex` L264--266) for any injective outer
boundary `outer : Fin 3 → Fin (n + 3)`: groupoid functor
$f : \mathrm{ColB}(n) \to \overset{abc}{\mathcal{G}}^4_{n+3}$. -/
@[expose] noncomputable def colBraidToFlipGroupoid (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) :
    ColoredBraidGroupoid n ⥤ AbstractFlipGroupoid n outer :=
  colBraidToFlipGroupoidStd n ⋙
    AbstractFlipGroupoid.mapPermFunctor
      (AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).1
      (AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).2

theorem colBraidToFlipGroupoid_def (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) :
    colBraidToFlipGroupoid n outer h_outer =
      colBraidToFlipGroupoidStd n ⋙
        AbstractFlipGroupoid.mapPermFunctor
          (AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).1
          (AbstractFlipGroupoid.stdOuterToOuterEquiv outer h_outer).2 := rfl

/-- Composite matrix representation $\mathrm{ColB}(n) \to \mathrm{GL}_{2n+1}(K)$ over any field $K$
(`main-en.tex` Theorems 2.1 & 2.2). -/
@[expose] noncomputable def colBraidRationalFieldRep (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ) :
    ColoredBraidGroupoid n ⥤ SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) K) :=
  colBraidToFlipGroupoid n outer h_outer ⋙ rationalFieldRepFunctor ζ hζ

/-- Composite rational matrix representation $\mathrm{ColB}(n) \to \mathrm{GL}_{2n+1}(\mathbb{Q})$
(`main-en.tex` Theorems 2.1 & 2.2). -/
noncomputable abbrev colBraidRationalRep (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) (ζ : Fin (n + 3) → ℚ) (hζ : Function.Injective ζ) :
    ColoredBraidGroupoid n ⥤ SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℚ) :=
  colBraidRationalFieldRep n outer h_outer ζ hζ

/-- Composite complex-orthogonal matrix representation
$\mathrm{ColB}(n) \to \mathrm{GL}_{2n+1}(\mathbb{C})$ (`main-en.tex` Theorems 2.1 & 2.3). -/
@[expose] noncomputable def colBraidOrthogRep (n : ℕ) (outer : Fin 3 → Fin (n + 3))
    (h_outer : Function.Injective outer) (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ) :
    ColoredBraidGroupoid n ⥤ SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℂ) :=
  colBraidToFlipGroupoid n outer h_outer ⋙ orthogRepFunctor ζ hζ

/-- Standard-outer specialization of `colBraidRationalFieldRep`. -/
@[expose] noncomputable def colBraidRationalFieldRepStd (n : ℕ) {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ) :
    ColoredBraidGroupoid n ⥤ SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) K) :=
  colBraidToFlipGroupoidStd n ⋙ rationalFieldRepFunctor ζ hζ

/-- Standard-outer specialization of `colBraidRationalRep`. -/
noncomputable abbrev colBraidRationalRepStd (n : ℕ)
    (ζ : Fin (n + 3) → ℚ) (hζ : Function.Injective ζ) :
    ColoredBraidGroupoid n ⥤ SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℚ) :=
  colBraidRationalFieldRepStd n ζ hζ

/-- Standard-outer specialization of `colBraidOrthogRep`. -/
@[expose] noncomputable def colBraidOrthogRepStd (n : ℕ)
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ) :
    ColoredBraidGroupoid n ⥤ SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℂ) :=
  colBraidToFlipGroupoidStd n ⋙ orthogRepFunctor ζ hζ

end Papers.arxiv_2606_20473

end
