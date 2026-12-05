module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Zurab Janelidze and Ronald
   Kerario, "On Proximity Subgroups of Groups", arXiv:2611.11185 (v1),
   https://arxiv.org/abs/2611.11185. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11185.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FinCases

/-!
# Quantale Direct Images, Non-Quantale Closure Counterexample, and Sublevel Subgroups

This module formalizes the remaining results of Section 2 of Dayaram, Janelidze, and Kerario's
paper *On proximity subgroups of groups* (`arXiv:2611.11185v1`):

- Proposition 2.8 (`prop:quantaledirect`): When coefficient addition distributes over arbitrary
  meets, the raw fibre infimum `rawDirect f ν` is already a group norm and requires no norm
  closure, in particular for `ℝ≥0∞`-valued norms.
- Example 2.9 (`ex:closure`): On the five-element diamond lattice `M₃` with addition `⊔`, the
  raw fibre infimum along `(C₂)⁴ → (C₂)²` fails the triangle inequality, while its norm
  closure is identically `0`.
- Proposition 2.10 (`prop:cuts`): The `a`-sublevel set `{g : G | ν g ≤ a}` is a subgroup for all
  `L`-valued norms iff `a + a = a`, and all sublevel sets are subgroups iff `+ = ⊔`.

## Main declarations

- `Papers.arxiv_2611_11185.rawDirect_isNorm_of_add_sInf`
- `Papers.arxiv_2611_11185.normClosure_rawDirect_eq_of_add_sInf`
- `Papers.arxiv_2611_11185.ennreal_normClosure_rawDirect_eq`
- `Papers.arxiv_2611_11185.DiamondM3`
- `Papers.arxiv_2611_11185.qClosureEx`
- `Papers.arxiv_2611_11185.νClosureEx`
- `Papers.arxiv_2611_11185.rawDirect_fails_triangle`
- `Papers.arxiv_2611_11185.normClosure_rawDirect_eq_zero`
- `Papers.arxiv_2611_11185.sublevelSet_isSubgroup_of_idempotent`
- `Papers.arxiv_2611_11185.sublevelSet_isSubgroup_iff_idempotent`
- `Papers.arxiv_2611_11185.all_sublevelSets_subgroup_iff_add_eq_sup`

## Source correspondence

Corresponds to Section 2, lines 399–458 of `paper.tex`
(`prop:quantaledirect`, `ex:closure`, `prop:cuts`).
-/

public section

namespace Papers.arxiv_2611_11185

open scoped ENNReal

universe u w

/-! ### Quantale direct images (Proposition 2.8) -/

private lemma add_iInf₂_of_add_sInf {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    (hdist : ∀ (a : L) (s : Set L), a + sInf s = sInf ((a + ·) '' s))
    {α : Type u} (a : L) (s : Set α) (f : α → L) :
    a + ⨅ x ∈ s, f x = ⨅ x ∈ s, (a + f x) := by
  rw [← sInf_image, hdist a (f '' s), Set.image_image, sInf_image]

private lemma iInf₂_add_of_add_sInf {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    (hdist : ∀ (a : L) (s : Set L), a + sInf s = sInf ((a + ·) '' s))
    {α : Type u} (s : Set α) (f : α → L) (b : L) :
    (⨅ x ∈ s, f x) + b = ⨅ x ∈ s, (f x + b) := by
  simpa only [add_comm] using add_iInf₂_of_add_sInf hdist b s f

/-- If addition distributes over arbitrary meets in `L`, then the raw fibre infimum `rawDirect f ν`
already satisfies the group norm axioms (`prop:quantaledirect`). -/
theorem rawDirect_isNorm_of_add_sInf {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] (hdist : ∀ (a : L) (s : Set L), a + sInf s = sInf ((a + ·) '' s))
    {G H : Type u} [Group G] [Group H] (f : G →* H) (ν : GroupNormVal L G) :
    rawDirect f ν 1 = 0 ∧
      (∀ h : H, rawDirect f ν h⁻¹ = rawDirect f ν h) ∧
      (∀ h₁ h₂ : H,
        rawDirect f ν (h₁ * h₂) ≤ rawDirect f ν h₁ + rawDirect f ν h₂) := by
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm ?_ (mcl_zero_le _)
    rw [rawDirect_apply]
    exact (iInf₂_le (1 : G) (map_one f)).trans_eq ν.map_one
  · intro h
    have hle : ∀ k : H, rawDirect f ν k⁻¹ ≤ rawDirect f ν k := by
      intro k
      rw [rawDirect_apply, rawDirect_apply]
      refine le_iInf₂ fun g hg ↦ ?_
      change f g = k at hg
      have hg' : f g⁻¹ = k⁻¹ := by rw [map_inv, hg]
      exact (iInf₂_le g⁻¹ hg').trans_eq (ν.map_inv g)
    exact le_antisymm (hle h) (by simpa using hle h⁻¹)
  · intro h₁ h₂
    rw [rawDirect_apply, rawDirect_apply, rawDirect_apply]
    rw [iInf₂_add_of_add_sInf hdist]
    refine le_iInf₂ fun g₁ hg₁ ↦ ?_
    rw [add_iInf₂_of_add_sInf hdist]
    refine le_iInf₂ fun g₂ hg₂ ↦ ?_
    change f g₁ = h₁ at hg₁
    change f g₂ = h₂ at hg₂
    have hmul : f (g₁ * g₂) = h₁ * h₂ := by rw [map_mul, hg₁, hg₂]
    exact (iInf₂_le (g₁ * g₂) hmul).trans (ν.map_mul_le g₁ g₂)

/-- When addition distributes over arbitrary meets in `L`, direct image equals the raw fibre
infimum without norm closure (`prop:quantaledirect`). -/
theorem normClosure_rawDirect_eq_of_add_sInf {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] (hdist : ∀ (a : L) (s : Set L), a + sInf s = sInf ((a + ·) '' s))
    {G H : Type u} [Group G] [Group H] (f : G →* H) (ν : GroupNormVal L G) (h : H) :
    normClosure (rawDirect f ν) h = rawDirect f ν h := by
  have hnorm := rawDirect_isNorm_of_add_sInf hdist f ν
  let μ : GroupNormVal L H :=
    { toFun := rawDirect f ν
      map_one' := hnorm.1
      map_inv' := hnorm.2.1
      map_mul_le' := hnorm.2.2 }
  exact le_antisymm (normClosure_le _ h) (le_normClosure (η := μ) (fun _ ↦ le_rfl) h)

/-- For `ℝ≥0∞`-valued group norms, the direct image coincides with the raw fibre infimum
(`prop:quantaledirect`). -/
theorem ennreal_normClosure_rawDirect_eq {G H : Type u} [Group G] [Group H]
    (f : G →* H) (ν : GroupNormVal ℝ≥0∞ G) (h : H) :
    @normClosure ℝ≥0∞ _ _ ennreal_isAdditiveMCL _ _ (rawDirect f ν) h =
      rawDirect f ν h := by
  have hdist : ∀ (a : ℝ≥0∞) (s : Set ℝ≥0∞), a + sInf s = sInf ((a + ·) '' s) := by
    intro a s
    rw [ENNReal.add_sInf, sInf_image]
  exact @normClosure_rawDirect_eq_of_add_sInf ℝ≥0∞ _ _ ennreal_isAdditiveMCL
    hdist G H _ _ f ν h

/-! ### Example where norm closure cannot be omitted (Example 2.9) -/

/-- The five-element diamond lattice `M₃ = {⊥, a, b, c, ⊤}` with three incomparable atoms. -/
inductive DiamondM3 : Type
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

instance instFintypeDiamondM3 : Fintype DiamondM3 where
  elems := {.bot, .a, .b, .c, .top}
  complete x := by cases x <;> decide

/-- Boolean order relation on `DiamondM3`. -/
@[expose] def diamondM3Le (x y : DiamondM3) : Bool :=
  match x, y with
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

/-- Join operation on `DiamondM3`. -/
@[expose] def diamondM3Sup (x y : DiamondM3) : DiamondM3 :=
  match x, y with
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .top

/-- Meet operation on `DiamondM3`. -/
@[expose] def diamondM3Inf (x y : DiamondM3) : DiamondM3 :=
  match x, y with
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .bot

instance instLE_DiamondM3 : LE DiamondM3 where
  le x y := diamondM3Le x y = true

instance instDecidableLEDiamondM3 : DecidableRel (α := DiamondM3) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (diamondM3Le x y = true))

instance instLatticeDiamondM3 : Lattice DiamondM3 where
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := diamondM3Sup
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := diamondM3Inf
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instBoundedOrderDiamondM3 : BoundedOrder DiamondM3 where
  top := .top
  le_top x := by cases x <;> rfl
  bot := .bot
  bot_le x := by cases x <;> rfl

noncomputable instance instCompleteLatticeDiamondM3 : CompleteLattice DiamondM3 :=
  Fintype.toCompleteLattice DiamondM3

instance instNontrivialDiamondM3 : Nontrivial DiamondM3 :=
  ⟨⟨.bot, .top, by decide⟩⟩

instance instDecidableLESupAdditiveDiamondM3 :
    DecidableRel (α := SupAdditive DiamondM3) (· ≤ ·) :=
  fun x y ↦ inferInstanceAs (Decidable (x.val ≤ y.val))

/-- The group `(C₂)⁴` written multiplicatively. -/
abbrev G₄ : Type := Multiplicative (Fin 4 → ZMod 2)

/-- The group `(C₂)²` written multiplicatively. -/
abbrev G₂ : Type := Multiplicative (Fin 2 → ZMod 2)

/-- The surjective homomorphism `q : (C₂)⁴ → (C₂)²` sending `(u, v, w, z)` to
`(u + v, w + z)` (`ex:closure`). -/
@[expose] def qClosureEx : G₄ →* G₂ where
  toFun g := Multiplicative.ofAdd ![g.toAdd 0 + g.toAdd 1, g.toAdd 2 + g.toAdd 3]
  map_one' := by
    ext i
    fin_cases i <;> simp
  map_mul' g₁ g₂ := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp]
theorem qClosureEx_apply (g : G₄) :
    qClosureEx g = Multiplicative.ofAdd ![g.toAdd 0 + g.toAdd 1, g.toAdd 2 + g.toAdd 3] := by
  rfl

/-- Raw `DiamondM3`-valued function defining the norm `ν` on `(C₂)⁴` in `ex:closure`. -/
@[expose] def νClosureExVal (g : G₄) : DiamondM3 :=
  let v := g.toAdd
  if v = 0 then .bot
  else if v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 then .a
  else if v 0 = 0 ∧ v 3 = 0 then .b
  else if v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 then .c
  else .top

private lemma zmod2_neg_eq (z : ZMod 2) : -z = z := by
  fin_cases z <;> rfl

private lemma g4_inv_eq (g : G₄) : g⁻¹ = g := by
  ext i
  exact zmod2_neg_eq (g.toAdd i)

private lemma νClosureExVal_mul_le (g h : G₄) :
    νClosureExVal (g * h) ≤ diamondM3Sup (νClosureExVal g) (νClosureExVal h) := by
  by_cases hg : g.toAdd = 0
  · have hg1 : g = 1 := Multiplicative.toAdd.injective hg
    subst hg1
    rw [one_mul]
    have hbot : νClosureExVal 1 = .bot := rfl
    rw [hbot]
    change νClosureExVal h ≤ diamondM3Sup .bot (νClosureExVal h)
    cases νClosureExVal h <;> rfl
  · by_cases hh : h.toAdd = 0
    · have hh1 : h = 1 := Multiplicative.toAdd.injective hh
      subst hh1
      rw [mul_one]
      have hbot : νClosureExVal 1 = .bot := rfl
      rw [hbot]
      change νClosureExVal g ≤ diamondM3Sup (νClosureExVal g) .bot
      cases νClosureExVal g <;> rfl
    · have hbranch : ∀ x : DiamondM3,
          (νClosureExVal g = .a → νClosureExVal h = .a → νClosureExVal (g * h) ≤ .a) ∧
          (νClosureExVal g = .b → νClosureExVal h = .b → νClosureExVal (g * h) ≤ .b) ∧
          (νClosureExVal g = .c → νClosureExVal h = .c → νClosureExVal (g * h) ≤ .c) := by
        intro _
        refine ⟨?_, ?_, ?_⟩
        · intro hga hha
          have h123g : g.toAdd 1 = 0 ∧ g.toAdd 2 = 0 ∧ g.toAdd 3 = 0 := by
            simp only [νClosureExVal, hg, ↓reduceIte] at hga
            split_ifs at hga with h1
            exact h1
          have h123h : h.toAdd 1 = 0 ∧ h.toAdd 2 = 0 ∧ h.toAdd 3 = 0 := by
            simp only [νClosureExVal, hh, ↓reduceIte] at hha
            split_ifs at hha with h1
            exact h1
          have h123 : (g * h).toAdd 1 = 0 ∧ (g * h).toAdd 2 = 0 ∧ (g * h).toAdd 3 = 0 := by
            simp [h123g.1, h123g.2.1, h123g.2.2, h123h.1, h123h.2.1, h123h.2.2]
          dsimp only [νClosureExVal]
          split_ifs with h0
          · rfl
          · rfl
        · intro hgb hhb
          have h03g : g.toAdd 0 = 0 ∧ g.toAdd 3 = 0 := by
            simp only [νClosureExVal, hg, ↓reduceIte] at hgb
            split_ifs at hgb with h1 h2
            exact h2
          have h03h : h.toAdd 0 = 0 ∧ h.toAdd 3 = 0 := by
            simp only [νClosureExVal, hh, ↓reduceIte] at hhb
            split_ifs at hhb with h1 h2
            exact h2
          have h03 : (g * h).toAdd 0 = 0 ∧ (g * h).toAdd 3 = 0 := by
            simp [h03g.1, h03g.2, h03h.1, h03h.2]
          have h12 : ¬ ((g * h).toAdd 1 = 0 ∧ (g * h).toAdd 2 = 0 ∧ (g * h).toAdd 3 = 0) ∨
              (g * h).toAdd = 0 := by
            by_cases h1 : (g * h).toAdd 1 = 0
            · by_cases h2 : (g * h).toAdd 2 = 0
              · right
                ext i
                fin_cases i
                · exact h03.1
                · exact h1
                · exact h2
                · exact h03.2
              · left; exact fun h ↦ h2 h.2.1
            · left; exact fun h ↦ h1 h.1
          dsimp only [νClosureExVal]
          split_ifs with hz ha
          · rfl
          · rcases h12 with hne | heq
            · exact absurd ha hne
            · exact absurd heq hz
          · rfl
        · intro hgc hhc
          have h012g : g.toAdd 0 = 0 ∧ g.toAdd 1 = 0 ∧ g.toAdd 2 = 0 := by
            simp only [νClosureExVal, hg, ↓reduceIte] at hgc
            split_ifs at hgc with h1 h2 h3
            exact h3
          have h012h : h.toAdd 0 = 0 ∧ h.toAdd 1 = 0 ∧ h.toAdd 2 = 0 := by
            simp only [νClosureExVal, hh, ↓reduceIte] at hhc
            split_ifs at hhc with h1 h2 h3
            exact h3
          have h012 : (g * h).toAdd 0 = 0 ∧ (g * h).toAdd 1 = 0 ∧ (g * h).toAdd 2 = 0 := by
            simp [h012g.1, h012g.2.1, h012g.2.2, h012h.1, h012h.2.1, h012h.2.2]
          dsimp only [νClosureExVal]
          split_ifs with hz ha hb
          · rfl
          · have hzero : (g * h).toAdd = 0 := by
              ext i
              fin_cases i
              · exact h012.1
              · exact h012.2.1
              · exact h012.2.2
              · exact ha.2.2
            exact absurd hzero hz
          · have hzero : (g * h).toAdd = 0 := by
              ext i
              fin_cases i
              · exact h012.1
              · exact h012.2.1
              · exact h012.2.2
              · exact hb.2
            exact absurd hzero hz
          · rfl
      have hne_bot_g : νClosureExVal g ≠ .bot := by
        simp only [νClosureExVal, hg, ↓reduceIte]
        split_ifs <;> decide
      have hne_bot_h : νClosureExVal h ≠ .bot := by
        simp only [νClosureExVal, hh, ↓reduceIte]
        split_ifs <;> decide
      have htop : ∀ y : DiamondM3, y ≤ .top := fun y ↦ by cases y <;> rfl
      rcases (hbranch .bot) with ⟨ha, hb, hc⟩
      cases hgv : νClosureExVal g with
      | bot => exact absurd hgv hne_bot_g
      | top =>
        have : diamondM3Sup .top (νClosureExVal h) = .top := by
          cases νClosureExVal h <;> rfl
        rw [this]
        exact htop _
      | a =>
        cases hhv : νClosureExVal h with
        | bot => exact absurd hhv hne_bot_h
        | a => exact ha hgv hhv
        | b => exact htop _
        | c => exact htop _
        | top => exact htop _
      | b =>
        cases hhv : νClosureExVal h with
        | bot => exact absurd hhv hne_bot_h
        | a => exact htop _
        | b => exact hb hgv hhv
        | c => exact htop _
        | top => exact htop _
      | c =>
        cases hhv : νClosureExVal h with
        | bot => exact absurd hhv hne_bot_h
        | a => exact htop _
        | b => exact htop _
        | c => exact hc hgv hhv
        | top => exact htop _

/-- The `SupAdditive DiamondM3`-valued norm `ν` on `(C₂)⁴` in `ex:closure`. -/
@[expose] def νClosureEx : GroupNormVal (SupAdditive DiamondM3) G₄ where
  toFun g := ⟨νClosureExVal g⟩
  map_one' := by
    apply SupAdditive.ext
    decide
  map_inv' g := by
    rw [g4_inv_eq]
  map_mul_le' g h := by
    change diamondM3Le (νClosureExVal (g * h))
      (diamondM3Sup (νClosureExVal g) (νClosureExVal h)) = true
    exact νClosureExVal_mul_le g h

@[simp]
theorem νClosureEx_apply (g : G₄) : νClosureEx g = ⟨νClosureExVal g⟩ := by
  rfl

/-- Element `x = (1, 0)` of `(C₂)²` in `ex:closure`. -/
@[expose] def xClosureEx : G₂ := Multiplicative.ofAdd ![1, 0]

/-- Element `y = (0, 1)` of `(C₂)²` in `ex:closure`. -/
@[expose] def yClosureEx : G₂ := Multiplicative.ofAdd ![0, 1]

/-- First raw fibre value `(r_q ν)(1, 0) = 0` (`ex:closure`). -/
theorem rawDirect_qClosureEx_x :
    rawDirect qClosureEx νClosureEx xClosureEx = 0 := by
  refine le_antisymm ?_ (mcl_zero_le _)
  rw [rawDirect_apply]
  let g₁ : G₄ := Multiplicative.ofAdd ![1, 0, 0, 0]
  let g₂ : G₄ := Multiplicative.ofAdd ![0, 1, 0, 0]
  have hg₁ : qClosureEx g₁ = xClosureEx := by
    ext i
    fin_cases i <;> simp [g₁, xClosureEx]
  have hg₂ : qClosureEx g₂ = xClosureEx := by
    ext i
    fin_cases i <;> simp [g₂, xClosureEx]
  have hle₁ : (⨅ g ∈ {g : G₄ | qClosureEx g = xClosureEx}, νClosureEx g) ≤ ⟨.a⟩ := by
    refine (iInf₂_le g₁ hg₁).trans ?_
    rw [νClosureEx_apply, SupAdditive.le_iff]
    decide
  have hle₂ : (⨅ g ∈ {g : G₄ | qClosureEx g = xClosureEx}, νClosureEx g) ≤ ⟨.b⟩ := by
    refine (iInf₂_le g₂ hg₂).trans ?_
    rw [νClosureEx_apply, SupAdditive.le_iff]
    decide
  refine le_trans (le_inf hle₁ hle₂) ?_
  have h1 : (⟨.a⟩ : SupAdditive DiamondM3) ⊓ ⟨.b⟩ ≤ ⟨.a⟩ := inf_le_left
  have h2 : (⟨.a⟩ : SupAdditive DiamondM3) ⊓ ⟨.b⟩ ≤ ⟨.b⟩ := inf_le_right
  have hval1 := (SupAdditive.le_iff _ _).mp h1
  have hval2 := (SupAdditive.le_iff _ _).mp h2
  rw [SupAdditive.le_iff, SupAdditive.zero_val]
  cases hval_eq : ((⟨.a⟩ : SupAdditive DiamondM3) ⊓ ⟨.b⟩).val with
  | bot => exact le_rfl
  | a => rw [hval_eq] at hval2; exact absurd hval2 (by decide)
  | b => rw [hval_eq] at hval1; exact absurd hval1 (by decide)
  | c => rw [hval_eq] at hval1; exact absurd hval1 (by decide)
  | top => rw [hval_eq] at hval1; exact absurd hval1 (by decide)

/-- Second raw fibre value `(r_q ν)(0, 1) = 0` (`ex:closure`). -/
theorem rawDirect_qClosureEx_y :
    rawDirect qClosureEx νClosureEx yClosureEx = 0 := by
  refine le_antisymm ?_ (mcl_zero_le _)
  rw [rawDirect_apply]
  let g₁ : G₄ := Multiplicative.ofAdd ![0, 0, 1, 0]
  let g₂ : G₄ := Multiplicative.ofAdd ![0, 0, 0, 1]
  have hg₁ : qClosureEx g₁ = yClosureEx := by
    ext i
    fin_cases i <;> simp [g₁, yClosureEx]
  have hg₂ : qClosureEx g₂ = yClosureEx := by
    ext i
    fin_cases i <;> simp [g₂, yClosureEx]
  have hle₁ : (⨅ g ∈ {g : G₄ | qClosureEx g = yClosureEx}, νClosureEx g) ≤ ⟨.b⟩ := by
    refine (iInf₂_le g₁ hg₁).trans ?_
    rw [νClosureEx_apply, SupAdditive.le_iff]
    decide
  have hle₂ : (⨅ g ∈ {g : G₄ | qClosureEx g = yClosureEx}, νClosureEx g) ≤ ⟨.c⟩ := by
    refine (iInf₂_le g₂ hg₂).trans ?_
    rw [νClosureEx_apply, SupAdditive.le_iff]
    decide
  refine le_trans (le_inf hle₁ hle₂) ?_
  have h1 : (⟨.b⟩ : SupAdditive DiamondM3) ⊓ ⟨.c⟩ ≤ ⟨.b⟩ := inf_le_left
  have h2 : (⟨.b⟩ : SupAdditive DiamondM3) ⊓ ⟨.c⟩ ≤ ⟨.c⟩ := inf_le_right
  have hval1 := (SupAdditive.le_iff _ _).mp h1
  have hval2 := (SupAdditive.le_iff _ _).mp h2
  rw [SupAdditive.le_iff, SupAdditive.zero_val]
  cases hval_eq : ((⟨.b⟩ : SupAdditive DiamondM3) ⊓ ⟨.c⟩).val with
  | bot => exact le_rfl
  | a => rw [hval_eq] at hval1; exact absurd hval1 (by decide)
  | b => rw [hval_eq] at hval2; exact absurd hval2 (by decide)
  | c => rw [hval_eq] at hval1; exact absurd hval1 (by decide)
  | top => rw [hval_eq] at hval1; exact absurd hval1 (by decide)

/-- Third raw fibre value `(r_q ν)(1, 1) = b` (`ex:closure`). -/
theorem rawDirect_qClosureEx_mul :
    rawDirect qClosureEx νClosureEx (xClosureEx * yClosureEx) = ⟨.b⟩ := by
  rw [rawDirect_apply]
  refine le_antisymm ?_ ?_
  · let g₀ : G₄ := Multiplicative.ofAdd ![0, 1, 1, 0]
    have hg₀ : qClosureEx g₀ = xClosureEx * yClosureEx := by
      ext i
      fin_cases i <;> simp [g₀, xClosureEx, yClosureEx]
    refine (iInf₂_le g₀ hg₀).trans ?_
    rw [νClosureEx_apply, SupAdditive.le_iff]
    decide
  · refine le_iInf₂ fun g hg ↦ ?_
    change qClosureEx g = xClosureEx * yClosureEx at hg
    rw [νClosureEx_apply, SupAdditive.le_iff]
    have h01 : g.toAdd 0 + g.toAdd 1 = 1 := by
      have h := congrArg (fun x : G₂ ↦ x.toAdd 0) hg
      simpa [qClosureEx_apply, xClosureEx, yClosureEx] using h
    have h23 : g.toAdd 2 + g.toAdd 3 = 1 := by
      have h := congrArg (fun x : G₂ ↦ x.toAdd 1) hg
      simpa [qClosureEx_apply, xClosureEx, yClosureEx] using h
    have hne0 : g.toAdd ≠ 0 := by
      intro hz
      rw [hz] at h01
      simp at h01
    dsimp only [νClosureExVal]
    split_ifs with hz ha hb hc
    · exact absurd hz hne0
    · rw [ha.2.1, ha.2.2, add_zero] at h23
      exact absurd h23 zero_ne_one
    · rfl
    · rw [hc.1, hc.2.1, add_zero] at h01
      exact absurd h01 zero_ne_one
    · decide

/-- The raw fibre infimum `r_q ν` fails the triangle inequality (`ex:closure`). -/
theorem rawDirect_fails_triangle :
    ¬ (rawDirect qClosureEx νClosureEx (xClosureEx * yClosureEx) ≤
        rawDirect qClosureEx νClosureEx xClosureEx +
          rawDirect qClosureEx νClosureEx yClosureEx) := by
  rw [rawDirect_qClosureEx_mul, rawDirect_qClosureEx_x, rawDirect_qClosureEx_y, add_zero]
  rw [SupAdditive.le_iff, SupAdditive.zero_val]
  decide

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

/-- The norm closure of `r_q ν` is identically zero (`ex:closure`). -/
theorem normClosure_rawDirect_eq_zero :
    ∀ h : G₂, normClosure (rawDirect qClosureEx νClosureEx) h = 0 := by
  intro h
  refine le_antisymm ?_ (mcl_zero_le _)
  rw [normClosure_apply]
  refine iSup₂_le fun η hη ↦ ?_
  have hx0 : η xClosureEx = 0 :=
    le_antisymm ((hη xClosureEx).trans_eq rawDirect_qClosureEx_x) (mcl_zero_le _)
  have hy0 : η yClosureEx = 0 :=
    le_antisymm ((hη yClosureEx).trans_eq rawDirect_qClosureEx_y) (mcl_zero_le _)
  have hxy0 : η (xClosureEx * yClosureEx) = 0 :=
    le_antisymm ((η.map_mul_le xClosureEx yClosureEx).trans (by rw [hx0, hy0, add_zero]))
      (mcl_zero_le _)
  have hall : h = 1 ∨ h = xClosureEx ∨ h = yClosureEx ∨ h = xClosureEx * yClosureEx := by
    have h0 := zmod2_eq_zero_or_one (h.toAdd 0)
    have h1 := zmod2_eq_zero_or_one (h.toAdd 1)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left
      ext i
      fin_cases i <;> simp [h0, h1]
    · right; right; left
      ext i
      fin_cases i <;> simp [h0, h1, yClosureEx]
    · right; left
      ext i
      fin_cases i <;> simp [h0, h1, xClosureEx]
    · right; right; right
      ext i
      fin_cases i <;> simp [h0, h1, xClosureEx, yClosureEx]
  rcases hall with rfl | rfl | rfl | rfl
  · simp
  · exact le_of_eq hx0
  · exact le_of_eq hy0
  · exact le_of_eq hxy0

/-! ### Sublevel sets as subgroups (Proposition 2.10) -/

/-- If `a + a = a` in `L`, then the `a`-sublevel set `{g : G | ν g ≤ a}` is a subgroup of `G`
for every `L`-valued norm `ν` (`prop:cuts`). -/
theorem sublevelSet_isSubgroup_of_idempotent {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] {a : L} (ha : a + a = a) {G : Type u} [Group G] (ν : GroupNormVal L G) :
    ∃ H : Subgroup G, (H : Set G) = {g : G | ν g ≤ a} := by
  refine ⟨
    { carrier := {g : G | ν g ≤ a}
      one_mem' := by
        change ν 1 ≤ a
        rw [ν.map_one]
        exact mcl_zero_le a
      mul_mem' := by
        intro x y hx hy
        change ν (x * y) ≤ a
        exact (ν.map_mul_le x y).trans ((mcl_add_le_add hx hy).trans_eq ha)
      inv_mem' := by
        intro x hx
        change ν x⁻¹ ≤ a
        simpa [ν.map_inv] using hx },
    rfl⟩

private def kleinCutNormAddFun {L : Type w} [AddCommMonoid L]
    (a : L) (p : ZMod 2 × ZMod 2) : L :=
  if p = (0, 0) then 0
  else if p = (1, 1) then a + a
  else a

private lemma kleinCutNormAddFun_add_le {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] (a : L) (p q : ZMod 2 × ZMod 2) :
    kleinCutNormAddFun a (p + q) ≤ kleinCutNormAddFun a p + kleinCutNormAddFun a q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  rcases zmod2_eq_zero_or_one x₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one x₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y₂ with rfl | rfl <;>
    simp only [kleinCutNormAddFun, Prod.mk_add_mk, add_zero, zero_add,
      CharTwo.add_self_eq_zero, ↓reduceIte, Prod.mk.injEq, one_ne_zero, zero_ne_one,
      and_self, and_true, and_false]
  all_goals
    first
    | exact le_rfl
    | exact mcl_zero_le _
    | exact mcl_left_le_add a (a + a)
    | exact mcl_right_le_add (a + a) a

private def kleinCutNorm {L : Type w} [CompleteLattice L] [AddCommMonoid L] [IsAdditiveMCL L]
    (a : L) : GroupNormVal L (ULift.{u} (Multiplicative (ZMod 2 × ZMod 2))) where
  toFun g := kleinCutNormAddFun a g.down.toAdd
  map_one' := by
    change kleinCutNormAddFun a (0, 0) = 0
    simp [kleinCutNormAddFun]
  map_inv' g := by
    rcases g with ⟨g⟩
    have hx : -g.toAdd.1 = g.toAdd.1 := zmod2_neg_eq _
    have hy : -g.toAdd.2 = g.toAdd.2 := zmod2_neg_eq _
    have hneg : (-g.toAdd : ZMod 2 × ZMod 2) = g.toAdd := Prod.ext hx hy
    change kleinCutNormAddFun a (-g.toAdd) = kleinCutNormAddFun a g.toAdd
    rw [hneg]
  map_mul_le' g h := by
    change kleinCutNormAddFun a (g.down.toAdd + h.down.toAdd) ≤
      kleinCutNormAddFun a g.down.toAdd + kleinCutNormAddFun a h.down.toAdd
    exact kleinCutNormAddFun_add_le a g.down.toAdd h.down.toAdd

/-- For `a : L`, `{g : G | ν g ≤ a}` is a subgroup for every group `G` and every `L`-valued norm
`ν` if and only if `a + a = a` (`prop:cuts`). -/
theorem sublevelSet_isSubgroup_iff_idempotent {L : Type w} [CompleteLattice L] [AddCommMonoid L]
    [IsAdditiveMCL L] (a : L) :
    (∀ (G : Type u) [Group G] (ν : GroupNormVal L G),
      ∃ H : Subgroup G, (H : Set G) = {g : G | ν g ≤ a}) ↔ a + a = a := by
  constructor
  · intro hsub
    obtain ⟨H, hH⟩ :=
      hsub (ULift.{u} (Multiplicative (ZMod 2 × ZMod 2))) (kleinCutNorm (L := L) a)
    let x : ULift.{u} (Multiplicative (ZMod 2 × ZMod 2)) := ⟨Multiplicative.ofAdd (1, 0)⟩
    let y : ULift.{u} (Multiplicative (ZMod 2 × ZMod 2)) := ⟨Multiplicative.ofAdd (0, 1)⟩
    have hx : x ∈ H := by
      have hx' : x ∈ (H : Set _) := by
        rw [hH]
        change kleinCutNormAddFun a (1, 0) ≤ a
        simp [kleinCutNormAddFun]
      exact hx'
    have hy : y ∈ H := by
      have hy' : y ∈ (H : Set _) := by
        rw [hH]
        change kleinCutNormAddFun a (0, 1) ≤ a
        simp [kleinCutNormAddFun]
      exact hy'
    have hxy : x * y ∈ (H : Set _) := H.mul_mem hx hy
    rw [hH] at hxy
    have hle : a + a ≤ a := by
      change kleinCutNormAddFun a ((1, 0) + (0, 1)) ≤ a at hxy
      simpa [kleinCutNormAddFun] using hxy
    exact le_antisymm hle (mcl_left_le_add a a)
  · intro ha G _ ν
    exact sublevelSet_isSubgroup_of_idempotent ha ν

/-- All sublevel sets of all `L`-valued norms on all groups are subgroups if and only if
coefficient addition in `L` coincides with binary join (`prop:cuts`). -/
theorem all_sublevelSets_subgroup_iff_add_eq_sup {L : Type w} [CompleteLattice L]
    [AddCommMonoid L] [IsAdditiveMCL L] :
    (∀ (a : L) (G : Type u) [Group G] (ν : GroupNormVal L G),
      ∃ H : Subgroup G, (H : Set G) = {g : G | ν g ≤ a}) ↔ ∀ a b : L, a + b = a ⊔ b := by
  constructor
  · intro h
    rw [mcl_add_eq_sup_iff_idempotent]
    intro a
    exact (sublevelSet_isSubgroup_iff_idempotent (L := L) a).mp (h a)
  · intro h a G _ ν
    have ha : a + a = a := (mcl_add_eq_sup_iff_idempotent.mp h) a
    exact sublevelSet_isSubgroup_of_idempotent ha ν

end Papers.arxiv_2611_11185
