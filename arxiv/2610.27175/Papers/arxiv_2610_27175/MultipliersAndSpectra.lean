module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Ilias S. Kotsireas, Stephen
   London, Pádraig Ó Catháin, "Recent progress in the construction of Hadamard matrices",
   arXiv:2610.27175 (v1), https://arxiv.org/abs/2610.27175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2610_27175.GroupDevelopedAndGS

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplier Groups, Supplementary Difference Sets, and Spectral Flatness

Formalization of Section 3.5 of
`surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`), proved under
standard Lean axioms:

1. **Multiplier groups & invariance**:
   `IsMultiplierInvariant`, orbit constancy (`isMultiplierInvariant_iff_orbit`), invariance of
   periodic autocorrelation under multipliers (`paf_apply_multiplier`), existence of a
   `U`-invariant translate when `gcd(|U|, m) = 1` (`exists_multiplierInvariant_translate`), and
   the prime-order orbit count `1 + (p - 1) / |U|` (`prime_multiplier_orbit_count`).
2. **Supplementary difference sets & divisible difference families** (lines 458–467):
   `negOneSupport`, `IsSupplementaryDiffSets`, `IsDivisibleDiffFamily`, equivalence with
   Eq. `\label{eq:twelve-paf}`, and the parameter relations `λ_2 = λ_1 + b / 4 + 1` and
   `k_1 + k_2 + k_3 + k_4 - λ_1 = v + b / 4`.
3. **Character Fourier transform & spectral flatness** (lines 469–476):
   `charTransform`, Wiener–Khinchin `normSq_charTransform_eq_sum_paf`, character energy
   `sum_normSq_charTransform_eq`, `spectralFlatness`, and Parseval's identity at `b = 0`
   (`parseval_spectralFlatness_b_zero`).

## Main declarations

- `IsMultiplierInvariant`, `isMultiplierInvariant_def`, `isMultiplierInvariant_iff`,
  `isMultiplierInvariant_iff_orbit`, `paf_apply_multiplier`, `paf_translate`,
  `exists_multiplierInvariant_translate`, `prime_multiplier_orbit_count`.
- `negOneSupport`, `paf_eq_card_sub_four_mul_diffCount`, `IsSupplementaryDiffSets`,
  `IsDivisibleDiffFamily`, `paf_sum_iff_isSupplementaryDiffSets`,
  `paf_sum_iff_isDivisibleDiffFamily`.
- `charTransform`, `normSq_charTransform_eq_sum_paf`, `sum_normSq_charTransform_eq`,
  `spectralFlatness`, `parseval_spectralFlatness_b_zero`, `tableTwelve_prime_orbit_counts`.

## Source correspondence

`surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`):
- Definition 2 `\label{def:multiplier}` (lines 382–387): `IsMultiplierInvariant`,
  `isMultiplierInvariant_iff_orbit`.
- Lemma 2 `\label{lem:multiplier-paf}` & coprime translate (lines 392–406):
  `paf_apply_multiplier`, `exists_multiplierInvariant_translate`, `prime_multiplier_orbit_count`.
- Supplementary difference sets & divisible difference families (lines 458–467):
  `IsSupplementaryDiffSets`, `IsDivisibleDiffFamily`, `paf_sum_iff_isSupplementaryDiffSets`,
  `paf_sum_iff_isDivisibleDiffFamily`.
- Character transform & spectral flatness `\Phi_f` (lines 469–476): `charTransform`,
  `normSq_charTransform_eq_sum_paf`, `sum_normSq_charTransform_eq`, `spectralFlatness`,
  `parseval_spectralFlatness_b_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27175

/-! ### 1. Multiplier Groups and Invariance -/

section Multipliers

/-- A map `f : G → ℤ` is **`U`-invariant** (and `U ≤ Aut(G)` is a **multiplier group** for `f`,
Definition `\label{def:multiplier}`) if `f (σ x) = f x` for all `σ ∈ U` and `x ∈ G`. -/
def IsMultiplierInvariant {G : Type*} [AddGroup G] (U : Set (G ≃+ G)) (f : G → ℤ) : Prop :=
  ∀ σ ∈ U, ∀ x : G, f (σ x) = f x

/-- Definitional expansion of `IsMultiplierInvariant`. -/
theorem isMultiplierInvariant_def {G : Type*} [AddGroup G]
    (U : Set (G ≃+ G)) (f : G → ℤ) :
    IsMultiplierInvariant U f = ∀ σ ∈ U, ∀ x : G, f (σ x) = f x := rfl

/-- Characterization of `IsMultiplierInvariant`. -/
theorem isMultiplierInvariant_iff {G : Type*} [AddGroup G]
    (U : Set (G ≃+ G)) (f : G → ℤ) :
    IsMultiplierInvariant U f ↔ ∀ σ ∈ U, ∀ x : G, f (σ x) = f x := Iff.rfl

/-- `f` is `U`-invariant if and only if `f` is constant on every `U`-orbit of `G`. -/
theorem isMultiplierInvariant_iff_orbit {G : Type*} [AddGroup G]
    (U : Set (G ≃+ G)) (f : G → ℤ) :
    IsMultiplierInvariant U f ↔ ∀ x y : G, (∃ σ ∈ U, σ x = y) → f y = f x := by
  refine ⟨fun hf x y ⟨σ, hσ, hxy⟩ ↦ ?_, fun horb σ hσ x ↦ horb x (σ x) ⟨σ, hσ, rfl⟩⟩
  rw [← hxy]
  exact hf σ hσ x

/-- **Lemma 2**: if `f` is `U`-invariant, then
`paf f (σ d) = paf f d` for every multiplier `σ ∈ U` and shift `d ∈ G`. -/
theorem paf_apply_multiplier {G : Type*} [AddGroup G] [Fintype G]
    {U : Set (G ≃+ G)} {f : G → ℤ} (hf : IsMultiplierInvariant U f)
    {σ : G ≃+ G} (hσ : σ ∈ U) (d : G) : paf f (σ d) = paf f d := by
  rw [paf_def, paf_def]
  refine (Fintype.sum_equiv σ.toEquiv (fun x ↦ f x * f (x + d))
    (fun x ↦ f x * f (x + σ d)) fun x ↦ ?_).symm
  dsimp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [← map_add, hf σ hσ x, hf σ hσ (x + d)]

/-- Translating `f` by any `g ∈ G` leaves its periodic autocorrelation `paf` unchanged. -/
theorem paf_translate {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℤ) (g d : G) :
    paf (fun x ↦ f (x - g)) d = paf f d := by
  rw [paf_def, paf_def]
  refine Fintype.sum_equiv (Equiv.subRight g) (fun x ↦ f (x - g) * f (x + d - g))
    (fun y ↦ f y * f (y + d)) fun x ↦ ?_
  simp only [Equiv.subRight_apply]
  congr 2
  abel

/-- If `U ≤ (ZMod m)ˣ` has order coprime to `m` and acts as a multiplier group on `D ⊆ ZMod m`
(`t D = D + g_t` with trivial additive stabilizer on `D`), then `D` admits a `U`-invariant
translate `D'` whose `{±1}`-indicator has the same periodic autocorrelation. -/
theorem exists_multiplierInvariant_translate {m : ℕ} [NeZero m]
    (U : Subgroup (ZMod m)ˣ) [Fintype U] (hcop : Nat.Coprime (Fintype.card U) m)
    (D : Finset (ZMod m)) [DecidableEq (ZMod m)]
    (hmult : ∀ u : U, ∃ g : ZMod m, D.image (fun x ↦ u.1.1 * x) = D.image (fun x ↦ x + g))
    (hnondeg : ∀ a b : ZMod m, D.image (fun x ↦ x + a) = D.image (fun x ↦ x + b) → a = b) :
    ∃ D' : Finset (ZMod m),
      (∀ u : U, D'.image (fun x ↦ u.1.1 * x) = D') ∧
      paf (fun x ↦ if x ∈ D' then (-1 : ℤ) else 1) =
        paf (fun x ↦ if x ∈ D then (-1 : ℤ) else 1) := by
  classical
  choose g hg using hmult
  have hcocycle : ∀ u v : U, g (u * v) = g u + u.1.1 * g v := by
    intro u v
    apply hnondeg
    calc D.image (fun x ↦ x + g (u * v))
        = D.image (fun x ↦ (u * v).1.1 * x) := (hg (u * v)).symm
      _ = (D.image (fun x ↦ v.1.1 * x)).image (fun y ↦ u.1.1 * y) := by
          rw [Finset.image_image]
          refine Finset.image_congr fun x _ ↦ ?_
          simp [Units.val_mul, mul_assoc]
      _ = (D.image (fun x ↦ x + g v)).image (fun y ↦ u.1.1 * y) := by rw [hg v]
      _ = (D.image (fun x ↦ u.1.1 * x)).image (fun y ↦ y + u.1.1 * g v) := by
          rw [Finset.image_image, Finset.image_image]
          refine Finset.image_congr fun x _ ↦ by dsimp; ring
      _ = (D.image (fun x ↦ x + g u)).image (fun y ↦ y + u.1.1 * g v) := by rw [hg u]
      _ = D.image (fun x ↦ x + (g u + u.1.1 * g v)) := by
          rw [Finset.image_image]
          refine Finset.image_congr fun x _ ↦ by dsimp; ring
  let cUnit : (ZMod m)ˣ := ZMod.unitOfCoprime (Fintype.card U) hcop
  have hcUnit : (cUnit.1 : ZMod m) = (Fintype.card U : ZMod m) := ZMod.coe_unitOfCoprime _ hcop
  have hinv : (cUnit⁻¹).1 * cUnit.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let g₀ : ZMod m := (cUnit⁻¹).1 * ∑ v : U, g v
  have hfix : ∀ u : U, g u + u.1.1 * g₀ = g₀ := by
    intro u
    have hsum : ∑ v : U, g (u * v) = ∑ v : U, g v :=
      Fintype.sum_equiv (Equiv.mulLeft u) (fun v ↦ g (u * v)) g (fun _ ↦ rfl)
    simp_rw [hcocycle u, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsum
    have hmul := congrArg (fun z : ZMod m ↦ (cUnit⁻¹).1 * z) hsum
    rw [mul_add, ← mul_assoc, ← hcUnit, hinv, one_mul,
      show (cUnit⁻¹).1 * (u.1.1 * ∑ v : U, g v) = u.1.1 * g₀ by dsimp [g₀]; ring] at hmul
    exact hmul
  refine ⟨D.image (fun x ↦ x + g₀), fun u ↦ ?_, ?_⟩
  · calc (D.image (fun x ↦ x + g₀)).image (fun y ↦ u.1.1 * y)
        = (D.image (fun x ↦ u.1.1 * x)).image (fun y ↦ y + u.1.1 * g₀) := by
          rw [Finset.image_image, Finset.image_image]
          refine Finset.image_congr fun x _ ↦ by dsimp; ring
      _ = (D.image (fun x ↦ x + g u)).image (fun y ↦ y + u.1.1 * g₀) := by rw [hg u]
      _ = D.image (fun x ↦ x + (g u + u.1.1 * g₀)) := by
          rw [Finset.image_image]
          refine Finset.image_congr fun x _ ↦ by dsimp; ring
      _ = D.image (fun x ↦ x + g₀) := by rw [hfix u]
  · ext d
    have hmem : ∀ x : ZMod m, (x ∈ D.image (fun y ↦ y + g₀)) ↔ x - g₀ ∈ D := fun x ↦ by
      simp only [Finset.mem_image]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun h ↦ ⟨x - g₀, h, sub_add_cancel x g₀⟩⟩
      have : y = x - g₀ := eq_sub_of_add_eq hyx
      rwa [← this]
    have hfn : (fun x : ZMod m ↦ if x ∈ D.image (fun y ↦ y + g₀) then (-1 : ℤ) else 1) =
        fun x ↦ if x - g₀ ∈ D then (-1 : ℤ) else 1 := funext fun x ↦ by
      simp only [hmem x, sub_eq_add_neg]
    rw [hfn]
    exact paf_translate (fun x ↦ if x ∈ D then (-1 : ℤ) else 1) g₀ d

/-- For a prime `p` and a subgroup `U ≤ (ZMod p)ˣ` acting multiplicatively on `ZMod p`, the
number of `U`-orbits on `ZMod p` is `1 + (p - 1) / |U|` (Section 3.5, line 405). -/
theorem prime_multiplier_orbit_count (p : ℕ) [Fact (Nat.Prime p)]
    (U : Subgroup (ZMod p)ˣ) [DecidablePred (· ∈ U)] :
    let inst : MulAction U (ZMod p) :=
      { smul := fun u x ↦ u.1.1 * x
        one_smul := fun x ↦ one_mul x
        mul_smul := fun u v x ↦ mul_assoc u.1.1 v.1.1 x }
    @Fintype.card (@MulAction.orbitRel.Quotient U (ZMod p) _ inst)
      (by classical exact Fintype.ofFinite _) =
      1 + (p - 1) / Fintype.card U := by
  classical
  intro inst
  let _ : MulAction U (ZMod p) := inst
  have hp : 1 ≤ p := (Fact.out : Nat.Prime p).pos
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := U) (X := ZMod p)
  have hfix1 : Fintype.card (MulAction.fixedBy (ZMod p) (1 : U)) = p := by
    have huniv : ∀ x : ZMod p, x ∈ MulAction.fixedBy (ZMod p) (1 : U) := fun x ↦ one_mul x
    rw [Fintype.card_of_subtype (Finset.univ : Finset (ZMod p)) (fun x ↦ by simp),
      Finset.card_univ, ZMod.card]
  have hfixNe : ∀ u : U, u ≠ 1 → Fintype.card (MulAction.fixedBy (ZMod p) u) = 1 := by
    intro u hu
    have hu1 : u.1.1 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hu (Subtype.ext (Units.ext h))
    have hzero : ∀ x : ZMod p, x ∈ MulAction.fixedBy (ZMod p) u ↔ x = 0 := fun x ↦ by
      change u.1.1 * x = x ↔ x = 0
      refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
      have hmul : (u.1.1 - 1) * x = 0 := by linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left hu1
    rw [Fintype.card_of_subtype ({0} : Finset (ZMod p)) (fun x ↦ by simp [hzero x]),
      Finset.card_singleton]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : U)), hfix1] at hburn
  have herase : ∑ u ∈ Finset.univ.erase (1 : U), Fintype.card (MulAction.fixedBy (ZMod p) u) =
      Fintype.card U - 1 := by
    have h1 : ∀ u ∈ Finset.univ.erase (1 : U),
        Fintype.card (MulAction.fixedBy (ZMod p) u) = 1 :=
      fun u hu ↦ hfixNe u (Finset.ne_of_mem_erase hu)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, smul_eq_mul, mul_one]
  rw [herase] at hburn
  have hUpos : 0 < Fintype.card U := Fintype.card_pos
  have htot : p + (Fintype.card U - 1) = (1 + (p - 1) / Fintype.card U) * Fintype.card U := by
    have hdvd : Fintype.card U ∣ p - 1 := by
      have hsub := Subgroup.card_subgroup_dvd_card U
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units] at hsub
      exact hsub
    have hmul : (p - 1) / Fintype.card U * Fintype.card U = p - 1 := Nat.div_mul_cancel hdvd
    calc p + (Fintype.card U - 1) = Fintype.card U + (p - 1) := by omega
      _ = 1 * Fintype.card U + (p - 1) / Fintype.card U * Fintype.card U := by
          rw [one_mul, hmul]
      _ = (1 + (p - 1) / Fintype.card U) * Fintype.card U := by ring
  convert Nat.eq_of_mul_eq_mul_right hUpos (hburn.symm.trans htot)

end Multipliers

/-! ### 2. Supplementary Difference Sets and Divisible Difference Families -/

section DifferenceFamilies

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The support `D_f = {x ∈ G | f x = -1}` of `-1` entries of `f : G → ℤ`. -/
def negOneSupport (f : G → ℤ) : Finset G :=
  Finset.univ.filter fun x ↦ f x = -1

/-- Count of ordered pairs `(x, y) ∈ D × D` with difference `x - y = d`. -/
def diffCount (D : Finset G) (d : G) : ℕ :=
  ((D ×ˢ D).filter fun p : G × G ↦ p.1 - p.2 = d).card

/-- Four subsets `(D₁, D₂, D₃, D₄)` of sizes `k₁, k₂, k₃, k₄` form **supplementary difference
sets** `4-{v; k₁, k₂, k₃, k₄; λ}` if every nonzero `d ∈ G` occurs `λ` times in total as a
difference `x - y` (`x, y ∈ Dᵢ`). -/
def IsSupplementaryDiffSets (D₁ D₂ D₃ D₄ : Finset G) (k₁ k₂ k₃ k₄ lam : ℕ) : Prop :=
  D₁.card = k₁ ∧ D₂.card = k₂ ∧ D₃.card = k₃ ∧ D₄.card = k₄ ∧
    ∀ d : G, d ≠ 0 → diffCount D₁ d + diffCount D₂ d + diffCount D₃ d + diffCount D₄ d = lam

/-- Four subsets `(D₁, D₂, D₃, D₄)` form a **divisible difference family** relative to `S ≤ G`
with parameters `(k₁, k₂, k₃, k₄; λ₁, λ₂)` if every `d ∈ S \ {0}` occurs `λ₁` times and every
`d ∈ G \ S` occurs `λ₂` times as a difference `x - y` (`x, y ∈ Dᵢ`). -/
def IsDivisibleDiffFamily (S : AddSubgroup G) (D₁ D₂ D₃ D₄ : Finset G)
    (k₁ k₂ k₃ k₄ lam₁ lam₂ : ℕ) : Prop :=
  D₁.card = k₁ ∧ D₂.card = k₂ ∧ D₃.card = k₃ ∧ D₄.card = k₄ ∧
    (∀ d : G, d ≠ 0 → d ∈ S →
      diffCount D₁ d + diffCount D₂ d + diffCount D₃ d + diffCount D₄ d = lam₁) ∧
    (∀ d : G, d ∉ S →
      diffCount D₁ d + diffCount D₂ d + diffCount D₃ d + diffCount D₄ d = lam₂)

/-- Relating `paf f d` for a `{±1}`-function `f` to `k = |(negOneSupport f)|` and
`diffCount (negOneSupport f) d`: `paf f d = |G| - 4 k + 4 diffCount (negOneSupport f) d`. -/
theorem paf_eq_card_sub_four_mul_diffCount {f : G → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1) (d : G) :
    paf f d = (Fintype.card G : ℤ) - 4 * ((negOneSupport f).card : ℤ) +
      4 * (diffCount (negOneSupport f) d : ℤ) := by
  let D := negOneSupport f
  have hindicator : ∀ x : G, f x = 1 - 2 * if x ∈ D then (1 : ℤ) else 0 := fun x ↦ by
    rcases hf x with h | h <;> simp [D, negOneSupport, h]
  have hprod : ∀ x : G, f x * f (x + d) =
      1 - 2 * (if x ∈ D then (1 : ℤ) else 0) - 2 * (if x + d ∈ D then (1 : ℤ) else 0) +
        4 * (if x ∈ D ∧ x + d ∈ D then (1 : ℤ) else 0) := fun x ↦ by
    rw [hindicator x, hindicator (x + d)]
    by_cases hx : x ∈ D <;> by_cases hxd : x + d ∈ D <;> simp [hx, hxd]
  have hshiftCard : (Finset.univ.filter fun x : G ↦ x + d ∈ D).card = D.card := by
    refine Finset.card_bij (fun x _ ↦ x + d) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact add_right_cancel h
    · intro y hy; exact ⟨y - d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
        sub_add_cancel y d⟩
  have hpairCard : (Finset.univ.filter fun x : G ↦ x ∈ D ∧ x + d ∈ D).card = diffCount D d := by
    rw [diffCount]
    refine Finset.card_bij (fun x _ ↦ (x + d, x)) ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxD, hxdD⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxdD, hxD⟩, add_sub_cancel_left x d⟩
    · intro x₁ _ x₂ _ h; exact (Prod.mk.inj h).2
    · intro ⟨y, x⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hy : y = x + d := (sub_eq_iff_eq_add.mp hp.2).trans (add_comm d x)
      subst hy
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hp.1.2, hp.1.1⟩⟩, rfl⟩
  have hD : (Finset.univ.filter fun x : G ↦ x ∈ D) = D := by ext x; simp
  rw [paf_def]
  simp_rw [hprod]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
  rw [hD, hshiftCard, hpairCard]
  dsimp [D]; ring

/-- When `b ≤ 4` (`S = G`), Eq. `\label{eq:twelve-paf}` holds iff the `-1`-supports form
supplementary difference sets `4-{v; k₁, k₂, k₃, k₄; λ}` with `k₁ + k₂ + k₃ + k₄ - λ = v + b / 4`
(Section 3.5, lines 459–467). -/
theorem paf_sum_iff_isSupplementaryDiffSets (hG : 1 < Fintype.card G) {fX fY fZ fW : G → ℤ}
    (hfX : ∀ x, fX x = 1 ∨ fX x = -1) (hfY : ∀ x, fY x = 1 ∨ fY x = -1)
    (hfZ : ∀ x, fZ x = 1 ∨ fZ x = -1) (hfW : ∀ x, fW x = 1 ∨ fW x = -1)
    {b : ℤ} (hb4 : 4 ∣ b) :
    (∀ d : G, d ≠ 0 → paf fX d + paf fY d + paf fZ d + paf fW d = -b) ↔
      ∃ lam : ℕ,
        IsSupplementaryDiffSets (negOneSupport fX) (negOneSupport fY)
          (negOneSupport fZ) (negOneSupport fW)
          (negOneSupport fX).card (negOneSupport fY).card
          (negOneSupport fZ).card (negOneSupport fW).card lam ∧
        ((negOneSupport fX).card : ℤ) + (negOneSupport fY).card +
          (negOneSupport fZ).card + (negOneSupport fW).card - (lam : ℤ) =
          (Fintype.card G : ℤ) + b / 4 := by
  rcases hb4 with ⟨q, rfl⟩
  have hdiv : 4 * q / 4 = q := Int.mul_ediv_cancel_left q (by decide)
  have hpaf : ∀ d : G, paf fX d + paf fY d + paf fZ d + paf fW d =
      4 * (Fintype.card G : ℤ) -
        4 * ((negOneSupport fX).card + (negOneSupport fY).card +
          (negOneSupport fZ).card + (negOneSupport fW).card) +
        4 * ((diffCount (negOneSupport fX) d : ℤ) + diffCount (negOneSupport fY) d +
          diffCount (negOneSupport fZ) d + diffCount (negOneSupport fW) d) := fun d ↦ by
    rw [paf_eq_card_sub_four_mul_diffCount hfX d, paf_eq_card_sub_four_mul_diffCount hfY d,
      paf_eq_card_sub_four_mul_diffCount hfZ d, paf_eq_card_sub_four_mul_diffCount hfW d]
    ring
  have hex : ∃ d : G, d ≠ 0 := by
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hG
    exact exists_ne (0 : G)
  refine ⟨fun h ↦ ?_, fun ⟨lam, ⟨_, _, _, _, hsds⟩, hparam⟩ d hd ↦ ?_⟩
  · obtain ⟨d₀, hd₀⟩ := hex
    let lam := diffCount (negOneSupport fX) d₀ + diffCount (negOneSupport fY) d₀ +
      diffCount (negOneSupport fZ) d₀ + diffCount (negOneSupport fW) d₀
    have h0 := h d₀ hd₀
    rw [hpaf d₀] at h0
    refine ⟨lam, ⟨rfl, rfl, rfl, rfl, fun d hd ↦ ?_⟩, ?_⟩
    · have hd_eq := h d hd
      rw [hpaf d] at hd_eq
      have : (diffCount (negOneSupport fX) d : ℤ) + diffCount (negOneSupport fY) d +
          diffCount (negOneSupport fZ) d + diffCount (negOneSupport fW) d = (lam : ℤ) := by
        dsimp [lam]; linarith
      exact_mod_cast this
    · dsimp [lam]; rw [hdiv]; linarith
  · rw [hpaf d]
    have hlam : (diffCount (negOneSupport fX) d : ℤ) + diffCount (negOneSupport fY) d +
        diffCount (negOneSupport fZ) d + diffCount (negOneSupport fW) d = (lam : ℤ) := by
      exact_mod_cast hsds d hd
    rw [hdiv] at hparam
    linarith

/-- When `b ≥ 12` (`4 ∣ b`) and `S < G` is a proper nontrivial subgroup (`1 < |S| < |G|`),
Eq. `\label{eq:twelve-paf}` holds iff the `-1`-supports form a divisible difference family
relative to `S` with `λ₂ = λ₁ + b / 4 + 1` and `k₁ + k₂ + k₃ + k₄ - λ₁ = v + b / 4`
(Section 3.5, lines 462–467). -/
theorem paf_sum_iff_isDivisibleDiffFamily (S : AddSubgroup G)
    [Fintype S] [DecidablePred (· ∈ S)]
    (hS_nontriv : 1 < Fintype.card S) (hS_proper : S ≠ ⊤)
    {fX fY fZ fW : G → ℤ}
    (hfX : ∀ x, fX x = 1 ∨ fX x = -1) (hfY : ∀ x, fY x = 1 ∨ fY x = -1)
    (hfZ : ∀ x, fZ x = 1 ∨ fZ x = -1) (hfW : ∀ x, fW x = 1 ∨ fW x = -1)
    {b : ℤ} (hb4 : 4 ∣ b) :
    (∀ d : G, d ≠ 0 → paf fX d + paf fY d + paf fZ d + paf fW d = if d ∈ S then -b else 4) ↔
      ∃ lam₁ lam₂ : ℕ,
        IsDivisibleDiffFamily S (negOneSupport fX) (negOneSupport fY)
          (negOneSupport fZ) (negOneSupport fW)
          (negOneSupport fX).card (negOneSupport fY).card
          (negOneSupport fZ).card (negOneSupport fW).card lam₁ lam₂ ∧
        (lam₂ : ℤ) = (lam₁ : ℤ) + b / 4 + 1 ∧
        ((negOneSupport fX).card : ℤ) + (negOneSupport fY).card +
          (negOneSupport fZ).card + (negOneSupport fW).card - (lam₁ : ℤ) =
          (Fintype.card G : ℤ) + b / 4 := by
  rcases hb4 with ⟨q, rfl⟩
  have hdiv : 4 * q / 4 = q := Int.mul_ediv_cancel_left q (by decide)
  have hpaf : ∀ d : G, paf fX d + paf fY d + paf fZ d + paf fW d =
      4 * (Fintype.card G : ℤ) -
        4 * ((negOneSupport fX).card + (negOneSupport fY).card +
          (negOneSupport fZ).card + (negOneSupport fW).card) +
        4 * ((diffCount (negOneSupport fX) d : ℤ) + diffCount (negOneSupport fY) d +
          diffCount (negOneSupport fZ) d + diffCount (negOneSupport fW) d) := fun d ↦ by
    rw [paf_eq_card_sub_four_mul_diffCount hfX d, paf_eq_card_sub_four_mul_diffCount hfY d,
      paf_eq_card_sub_four_mul_diffCount hfZ d, paf_eq_card_sub_four_mul_diffCount hfW d]
    ring
  have hexS : ∃ d : G, d ≠ 0 ∧ d ∈ S := by
    have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hS_nontriv
    obtain ⟨⟨d, hdS⟩, hd0⟩ := exists_ne (0 : S)
    exact ⟨d, fun h ↦ hd0 (Subtype.ext h), hdS⟩
  have hexNotS : ∃ d : G, d ∉ S := by
    by_contra h
    push Not at h
    exact hS_proper (AddSubgroup.eq_top_iff' S |>.mpr h)
  refine ⟨fun h ↦ ?_, fun ⟨lam₁, lam₂, ⟨_, _, _, _, h1, h2⟩, hlam2, hparam⟩ d hd ↦ ?_⟩
  · obtain ⟨d₁, hd₁0, hd₁S⟩ := hexS
    obtain ⟨d₂, hd₂S⟩ := hexNotS
    have hd₂0 : d₂ ≠ 0 := fun h0 ↦ hd₂S (h0 ▸ S.zero_mem)
    let lam₁ := diffCount (negOneSupport fX) d₁ + diffCount (negOneSupport fY) d₁ +
      diffCount (negOneSupport fZ) d₁ + diffCount (negOneSupport fW) d₁
    let lam₂ := diffCount (negOneSupport fX) d₂ + diffCount (negOneSupport fY) d₂ +
      diffCount (negOneSupport fZ) d₂ + diffCount (negOneSupport fW) d₂
    have heq1 := h d₁ hd₁0
    simp only [hd₁S, ↓reduceIte, hpaf d₁] at heq1
    have heq2 := h d₂ hd₂0
    simp only [hd₂S, ↓reduceIte, hpaf d₂] at heq2
    refine ⟨lam₁, lam₂, ⟨rfl, rfl, rfl, rfl, fun d hd hdS ↦ ?_, fun d hdS ↦ ?_⟩, ?_, ?_⟩
    · have hd_eq := h d hd
      simp only [hdS, ↓reduceIte, hpaf d] at hd_eq
      have : (diffCount (negOneSupport fX) d : ℤ) + diffCount (negOneSupport fY) d +
          diffCount (negOneSupport fZ) d + diffCount (negOneSupport fW) d = (lam₁ : ℤ) := by
        dsimp [lam₁]; linarith
      exact_mod_cast this
    · have hd_ne0 : d ≠ 0 := fun h0 ↦ hdS (h0 ▸ S.zero_mem)
      have hd_eq := h d hd_ne0
      simp only [hdS, ↓reduceIte, hpaf d] at hd_eq
      have : (diffCount (negOneSupport fX) d : ℤ) + diffCount (negOneSupport fY) d +
          diffCount (negOneSupport fZ) d + diffCount (negOneSupport fW) d = (lam₂ : ℤ) := by
        dsimp [lam₂]; linarith
      exact_mod_cast this
    · dsimp [lam₁, lam₂]; rw [hdiv]; linarith
    · dsimp [lam₁]; rw [hdiv]; linarith
  · rw [hpaf d]
    rw [hdiv] at hlam2 hparam
    by_cases hdS : d ∈ S
    · simp only [hdS, ↓reduceIte]
      have hlam : (diffCount (negOneSupport fX) d : ℤ) + diffCount (negOneSupport fY) d +
          diffCount (negOneSupport fZ) d + diffCount (negOneSupport fW) d = (lam₁ : ℤ) := by
        exact_mod_cast h1 d hd hdS
      linarith
    · simp only [hdS, ↓reduceIte]
      have hlam : (diffCount (negOneSupport fX) d : ℤ) + diffCount (negOneSupport fY) d +
          diffCount (negOneSupport fZ) d + diffCount (negOneSupport fW) d = (lam₂ : ℤ) := by
        exact_mod_cast h2 d hdS
      linarith

end DifferenceFamilies

/-! ### 3. Character Fourier Transform and Spectral Flatness -/

section CharacterSpectra

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Character Fourier transform `\hat{f}(χ) = ∑_{x ∈ G} f(x) χ(x)` for an additive character
`χ : AddChar G ℂ` (Section 3.5, line 469). -/
def charTransform (f : G → ℤ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x : G, (f x : ℂ) * χ x

private lemma addChar_complex_normSq_eq_one {H : Type*} [AddCommGroup H] [Finite H]
    (χ : AddChar H ℂ) (x : H) :
    χ x * starRingEnd ℂ (χ x) = 1 := by
  have := Fintype.ofFinite H
  have hne : ∀ g : H, χ g ≠ 0 := fun g h0 ↦ by
    have h1 : χ g * χ (-g) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    simp [h0] at h1
  have hprod_ne : (∏ g : H, χ g) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ ↦ hne g
  have hpow : χ x ^ Fintype.card H = 1 := by
    have hshift : ∏ g : H, χ (g + x) = ∏ g : H, χ g :=
      Fintype.prod_equiv (Equiv.addRight x) (fun g ↦ χ (g + x)) χ (fun _ ↦ rfl)
    simp_rw [AddChar.map_add_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ] at hshift
    exact mul_left_cancel₀ hprod_ne (hshift.trans (mul_one _).symm)
  have hnorm1 : ‖χ x‖ = 1 := by
    have h1 : ‖χ x‖ ^ Fintype.card H = (1 : ℝ) ^ Fintype.card H := by
      rw [← norm_pow, hpow, norm_one, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_ne_zero).mp h1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
  norm_num

private lemma addChar_complex_conj_eq_neg {H : Type*} [AddCommGroup H] [Finite H]
    (χ : AddChar H ℂ) (x : H) :
    starRingEnd ℂ (χ x) = χ (-x) := by
  have h1 : χ x * starRingEnd ℂ (χ x) = 1 := addChar_complex_normSq_eq_one χ x
  have h2 : χ x * χ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)

/-- **Wiener–Khinchin identity** on finite abelian groups:
`‖\hat{f}(χ)‖^2 = ∑_{d ∈ G} PAF_f(d) χ(d)`. -/
theorem normSq_charTransform_eq_sum_paf (f : G → ℤ) (χ : AddChar G ℂ) :
    ((‖charTransform f χ‖ ^ 2 : ℝ) : ℂ) = ∑ d : G, ((paf f d : ℤ) : ℂ) * χ d := by
  have hnorm : ((‖charTransform f χ‖ ^ 2 : ℝ) : ℂ) =
      charTransform f χ * starRingEnd ℂ (charTransform f χ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm, charTransform, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_mul, map_intCast, addChar_complex_conj_eq_neg]
  have hterm : ∀ x y : G,
      (f x : ℂ) * χ x * ((f y : ℂ) * χ (-y)) =
        ((f y * f (y + (x - y)) : ℤ) : ℂ) * χ (x - y) := fun x y ↦ by
    have hxy : y + (x - y) = x := add_sub_cancel y x
    have hchi : χ x * χ (-y) = χ (x - y) := by
      rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    rw [hxy]
    push_cast
    calc (f x : ℂ) * χ x * ((f y : ℂ) * χ (-y))
        = (f y : ℂ) * (f x : ℂ) * (χ x * χ (-y)) := by ring
      _ = (f y : ℂ) * (f x : ℂ) * χ (x - y) := by rw [hchi]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hshift : ∀ y : G,
      ∑ x : G, ((f y * f (y + (x - y)) : ℤ) : ℂ) * χ (x - y) =
        ∑ d : G, ((f y * f (y + d) : ℤ) : ℂ) * χ d := fun y ↦
    Fintype.sum_equiv (Equiv.subRight y)
      (fun x ↦ ((f y * f (y + (x - y)) : ℤ) : ℂ) * χ (x - y))
      (fun d ↦ ((f y * f (y + d) : ℤ) : ℂ) * χ d) (fun _ ↦ rfl)
  simp_rw [hshift]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [paf_def, Int.cast_sum, Finset.sum_mul]

/-- **Character energy identity** (Section 3.5, line 470): if the four generators satisfy
Eq. `\label{eq:twelve-paf}` with `n = 4 |G| + b`, then for every character `χ` nontrivial on `S`,
`‖\hat{f_X}(χ)‖^2 + ‖\hat{f_Y}(χ)‖^2 + ‖\hat{f_Z}(χ)‖^2 + ‖\hat{f_W}(χ)‖^2 = n`. -/
theorem sum_normSq_charTransform_eq (S : AddSubgroup G) [DecidablePred (· ∈ S)]
    {fX fY fZ fW : G → ℤ}
    (hfX : ∀ x, fX x = 1 ∨ fX x = -1) (hfY : ∀ x, fY x = 1 ∨ fY x = -1)
    (hfZ : ∀ x, fZ x = 1 ∨ fZ x = -1) (hfW : ∀ x, fW x = 1 ∨ fW x = -1)
    {b : ℤ}
    (hpaf : ∀ d : G, d ≠ 0 → paf fX d + paf fY d + paf fZ d + paf fW d = if d ∈ S then -b else 4)
    {χ : AddChar G ℂ} (hχS : ∃ s ∈ S, χ s ≠ 1) :
    ‖charTransform fX χ‖ ^ 2 + ‖charTransform fY χ‖ ^ 2 +
      ‖charTransform fZ χ‖ ^ 2 + ‖charTransform fW χ‖ ^ 2 =
      (4 * (Fintype.card G : ℝ) + (b : ℝ)) := by
  classical
  have hpaf0 : ∀ f : G → ℤ, (∀ x, f x = 1 ∨ f x = -1) → paf f 0 = Fintype.card G := fun f hf ↦ by
    rw [paf_zero]
    have h1 : ∀ x : G, f x * f x = 1 := fun x ↦ by rcases hf x with h | h <;> simp [h]
    simp [h1]
  have hχ_ne_one : χ ≠ 1 := by
    obtain ⟨s, _, hs⟩ := hχS
    intro h1
    exact hs (by simp [h1])
  have hsumG : ∑ d : G, χ d = 0 := AddChar.sum_eq_zero_of_ne_one hχ_ne_one
  let χS : AddChar S ℂ := χ.compAddMonoidHom S.subtype
  have hχS_ne_one : χS ≠ 1 := by
    obtain ⟨s, hsS, hs⟩ := hχS
    intro h1
    have hval := DFunLike.congr_fun h1 ⟨s, hsS⟩
    exact hs hval
  have hsumS : ∑ d : G, (if d ∈ S then χ d else 0) = 0 := by
    have hsub : ∑ s : S, χ s.1 = 0 := AddChar.sum_eq_zero_of_ne_one hχS_ne_one
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (fun x ↦ by simp) χ] at hsub
    simpa [Finset.sum_filter] using hsub
  have hc : (((‖charTransform fX χ‖ ^ 2 : ℝ) : ℂ) + ((‖charTransform fY χ‖ ^ 2 : ℝ) : ℂ) +
      ((‖charTransform fZ χ‖ ^ 2 : ℝ) : ℂ) + ((‖charTransform fW χ‖ ^ 2 : ℝ) : ℂ)) =
      ((4 * (Fintype.card G : ℝ) + (b : ℝ) : ℝ) : ℂ) := by
    rw [normSq_charTransform_eq_sum_paf, normSq_charTransform_eq_sum_paf,
      normSq_charTransform_eq_sum_paf, normSq_charTransform_eq_sum_paf]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G))]
    simp only [AddChar.map_zero_eq_one, mul_one]
    have herase : ∑ d ∈ Finset.univ.erase (0 : G),
        (((paf fX d : ℤ) : ℂ) * χ d + ((paf fY d : ℤ) : ℂ) * χ d +
          ((paf fZ d : ℤ) : ℂ) * χ d + ((paf fW d : ℤ) : ℂ) * χ d) =
        ∑ d ∈ Finset.univ.erase (0 : G),
          (if d ∈ S then (-b : ℂ) * χ d else (4 : ℂ) * χ d) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
      have hsumd : ((paf fX d + paf fY d + paf fZ d + paf fW d : ℤ) : ℂ) =
          if d ∈ S then (-b : ℂ) else (4 : ℂ) := by
        rw [hpaf d hd0]
        split_ifs <;> push_cast <;> rfl
      calc ((paf fX d : ℤ) : ℂ) * χ d + ((paf fY d : ℤ) : ℂ) * χ d +
            ((paf fZ d : ℤ) : ℂ) * χ d + ((paf fW d : ℤ) : ℂ) * χ d
          = ((paf fX d + paf fY d + paf fZ d + paf fW d : ℤ) : ℂ) * χ d := by push_cast; ring
        _ = (if d ∈ S then (-b : ℂ) else (4 : ℂ)) * χ d := by rw [hsumd]
        _ = if d ∈ S then (-b : ℂ) * χ d else (4 : ℂ) * χ d := by split_ifs <;> rfl
    rw [herase]
    have hfull : ∑ d : G, (if d ∈ S then (-b : ℂ) * χ d else (4 : ℂ) * χ d) =
        (-b : ℂ) + ∑ d ∈ Finset.univ.erase (0 : G),
          (if d ∈ S then (-b : ℂ) * χ d else (4 : ℂ) * χ d) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G))]
      simp [S.zero_mem]
    have hzero : ∑ d : G, (if d ∈ S then (-b : ℂ) * χ d else (4 : ℂ) * χ d) = 0 := by
      have hterm : ∀ d : G, (if d ∈ S then (-b : ℂ) * χ d else (4 : ℂ) * χ d) =
          (-(b : ℂ) - 4) * (if d ∈ S then χ d else 0) + 4 * χ d := fun d ↦ by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsumS, hsumG, mul_zero, add_zero]
    rw [hzero] at hfull
    rw [hpaf0 fX hfX, hpaf0 fY hfY, hpaf0 fZ hfZ, hpaf0 fW hfW]
    push_cast
    linear_combination -hfull
  have hc' : (((‖charTransform fX χ‖ ^ 2 + ‖charTransform fY χ‖ ^ 2 +
      ‖charTransform fZ χ‖ ^ 2 + ‖charTransform fW χ‖ ^ 2 : ℝ) : ℂ)) =
      ((4 * (Fintype.card G : ℝ) + (b : ℝ) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_add] using hc
  exact Complex.ofReal_injective hc'

/-- **Spectral flatness** `\Phi_f` of a generator `f : G → ℤ` (Section 3.5, lines 472–473):
the mean of `(4 ‖\hat{f}(χ)‖^2 / n - 1)^2` over characters `χ` nontrivial on `S`. -/
noncomputable def spectralFlatness (S : AddSubgroup G) (n : ℝ) (f : G → ℤ) : ℝ :=
  let chars := by
    classical
    exact (Finset.univ : Finset (AddChar G ℂ)).filter fun χ ↦ ∃ s ∈ S, χ s ≠ 1
  (∑ χ ∈ chars, (4 * ‖charTransform f χ‖ ^ 2 / n - 1) ^ 2) / (chars.card : ℝ)

/-- **Parseval's identity for spectral flatness at `b = 0`** (Section 3.5, lines 473–475):
when `S = ⊤`, `n = 4 v`, `v = |G| ≥ 2`, and `f : G → {±1}` has row sum `s_f = ∑ x, f x`,
`v (v - 1) \Phi_f = ∑_{d ≠ 0} PAF_f(d)^2 - (s_f^2 - v)^2 / v`. -/
theorem parseval_spectralFlatness_b_zero [DecidableEq G] (hv : 2 ≤ Fintype.card G)
    {f : G → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let v : ℝ := Fintype.card G
    let sf : ℝ := ∑ x : G, (f x : ℝ)
    v * (v - 1) * spectralFlatness (G := G) ⊤ (4 * v) f =
      (∑ d ∈ Finset.univ.erase (0 : G), ((paf f d : ℤ) : ℝ) ^ 2) - (sf ^ 2 - v) ^ 2 / v := by
  classical
  intro v sf
  have hvpos : (0 : ℝ) < v := by dsimp [v]; exact_mod_cast (by omega : 0 < Fintype.card G)
  have hvne : v ≠ 0 := hvpos.ne'
  have hpaf0 : paf f 0 = Fintype.card G := by
    rw [paf_zero]
    have h1 : ∀ x : G, f x * f x = 1 := fun x ↦ by rcases hf x with h | h <;> simp [h]
    simp [h1]
  have horth : ∀ d₁ d₂ : G,
      ∑ χ : AddChar G ℂ, χ d₁ * starRingEnd ℂ (χ d₂) = if d₁ = d₂ then (v : ℂ) else 0 := by
    intro d₁ d₂
    have hor := AddChar.sum_char_star_mul_eq_ite (x := d₂) (y := d₁)
    have hswap : ∑ χ : AddChar G ℂ, χ d₁ * starRingEnd ℂ (χ d₂) =
        ∑ χ : AddChar G ℂ, star (χ d₂) * χ d₁ :=
      Finset.sum_congr rfl fun χ _ ↦ mul_comm _ _
    rw [hswap, hor]
    by_cases hd : d₁ = d₂
    · subst hd; simp [v]
    · simp [hd, Ne.symm hd]
  have hchar_card_nat : Fintype.card (AddChar G ℂ) = Fintype.card G := AddChar.card_eq
  have hchar_card : (Fintype.card (AddChar G ℂ) : ℝ) = v := by
    dsimp [v]; exact_mod_cast hchar_card_nat
  have hchars_eq : ((Finset.univ : Finset (AddChar G ℂ)).filter
      fun χ ↦ ∃ s ∈ (⊤ : AddSubgroup G), χ s ≠ 1) =
      (Finset.univ : Finset (AddChar G ℂ)).erase 1 := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AddSubgroup.mem_top,
      Finset.mem_erase, ne_eq, and_true]
    refine ⟨fun ⟨s, hs⟩ h1 ↦ hs (by simp [h1]), fun hne ↦ ?_⟩
    obtain ⟨s, hs⟩ := DFunLike.ne_iff.mp hne
    exact ⟨s, by simpa using hs⟩
  have hcards : (((Finset.univ : Finset (AddChar G ℂ)).filter
      fun χ ↦ ∃ s ∈ (⊤ : AddSubgroup G), χ s ≠ 1).card : ℝ) = v - 1 := by
    rw [hchars_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (by rw [hchar_card_nat]; omega), hchar_card, Nat.cast_one]
  have h1_val : ‖charTransform f 1‖ ^ 2 = sf ^ 2 := by
    have hc1 : charTransform f 1 = (sf : ℂ) := by
      simp [charTransform, sf]
    rw [hc1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsimp_term : ∀ χ : AddChar G ℂ,
      (4 * ‖charTransform f χ‖ ^ 2 / (4 * v) - 1) ^ 2 =
        (‖charTransform f χ‖ ^ 2 - v) ^ 2 / v ^ 2 := fun χ ↦ by
    have : 4 * ‖charTransform f χ‖ ^ 2 / (4 * v) - 1 =
        (‖charTransform f χ‖ ^ 2 - v) / v := by field_simp
    rw [this, div_pow]
  have hparseval_all : ∑ χ : AddChar G ℂ, (‖charTransform f χ‖ ^ 2) ^ 2 =
      v * ∑ d : G, ((paf f d : ℤ) : ℝ) ^ 2 := by
    have hc_all : ((∑ χ : AddChar G ℂ, (‖charTransform f χ‖ ^ 2) ^ 2 : ℝ) : ℂ) =
        ((v * ∑ d : G, ((paf f d : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      have hsq : ∀ χ : AddChar G ℂ,
          (((‖charTransform f χ‖ ^ 2) ^ 2 : ℝ) : ℂ) =
            (∑ d₁ : G, ((paf f d₁ : ℤ) : ℂ) * χ d₁) *
              starRingEnd ℂ (∑ d₂ : G, ((paf f d₂ : ℤ) : ℂ) * χ d₂) := fun χ ↦ by
        have hconj : starRingEnd ℂ (∑ d₂ : G, ((paf f d₂ : ℤ) : ℂ) * χ d₂) =
            ∑ d₂ : G, ((paf f d₂ : ℤ) : ℂ) * χ d₂ := by
          rw [← normSq_charTransform_eq_sum_paf, Complex.conj_ofReal]
        calc (((‖charTransform f χ‖ ^ 2) ^ 2 : ℝ) : ℂ)
            = ((‖charTransform f χ‖ ^ 2 : ℝ) : ℂ) * ((‖charTransform f χ‖ ^ 2 : ℝ) : ℂ) := by
                rw [sq, Complex.ofReal_mul]
          _ = (∑ d₁ : G, ((paf f d₁ : ℤ) : ℂ) * χ d₁) *
                (∑ d₂ : G, ((paf f d₂ : ℤ) : ℂ) * χ d₂) := by
                rw [normSq_charTransform_eq_sum_paf]
          _ = (∑ d₁ : G, ((paf f d₁ : ℤ) : ℂ) * χ d₁) *
                starRingEnd ℂ (∑ d₂ : G, ((paf f d₂ : ℤ) : ℂ) * χ d₂) := by
                rw [hconj]
      simp_rw [hsq, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, map_intCast]
      rw [Finset.sum_comm]
      have hswap : ∀ d₁ : G,
          ∑ χ : AddChar G ℂ, ∑ d₂ : G,
            ((paf f d₁ : ℤ) : ℂ) * χ d₁ * (((paf f d₂ : ℤ) : ℂ) * starRingEnd ℂ (χ d₂)) =
          ∑ d₂ : G, ((paf f d₁ : ℤ) : ℂ) * ((paf f d₂ : ℤ) : ℂ) *
            ∑ χ : AddChar G ℂ, χ d₁ * starRingEnd ℂ (χ d₂) := fun d₁ ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ ↦ by ring
      simp_rw [hswap, horth]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
      refine Finset.sum_congr rfl fun d₁ _ ↦ by push_cast; ring
    exact Complex.ofReal_injective hc_all
  have hparseval_deg1 : ∑ χ : AddChar G ℂ, ‖charTransform f χ‖ ^ 2 = v ^ 2 := by
    have hc1 : ((∑ χ : AddChar G ℂ, ‖charTransform f χ‖ ^ 2 : ℝ) : ℂ) = ((v ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      simp_rw [normSq_charTransform_eq_sum_paf]
      rw [Finset.sum_comm]
      have hinner : ∀ d : G, ∑ χ : AddChar G ℂ, ((paf f d : ℤ) : ℂ) * χ d =
          if d = 0 then (v : ℂ) * (v : ℂ) else 0 := fun d ↦ by
        rw [← Finset.mul_sum]
        by_cases hd : d = 0
        · subst hd
          simp only [↓reduceIte, hpaf0, Int.cast_natCast, AddChar.map_zero_eq_one,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hchar_card_nat]
          dsimp only [v]; push_cast; ring
        · simp only [hd, ↓reduceIte]
          have hor := horth d 0
          simp only [hd, ↓reduceIte, AddChar.map_zero_eq_one, map_one, mul_one] at hor
          rw [hor, mul_zero]
      simp_rw [hinner]
      simp [sq]
    exact Complex.ofReal_injective hc1
  have hsum_erase : ∑ χ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 1,
      (‖charTransform f χ‖ ^ 2 - v) ^ 2 =
      v * (∑ d ∈ Finset.univ.erase (0 : G), ((paf f d : ℤ) : ℝ) ^ 2) - (sf ^ 2 - v) ^ 2 := by
    have hfull_expand : ∑ χ : AddChar G ℂ, (‖charTransform f χ‖ ^ 2 - v) ^ 2 =
        v * (∑ d ∈ Finset.univ.erase (0 : G), ((paf f d : ℤ) : ℝ) ^ 2) := by
      have hexp : ∀ χ : AddChar G ℂ, (‖charTransform f χ‖ ^ 2 - v) ^ 2 =
          (‖charTransform f χ‖ ^ 2) ^ 2 - 2 * v * ‖charTransform f χ‖ ^ 2 + v ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hparseval_all, hparseval_deg1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hchar_card]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G)), hpaf0]
      dsimp [v]; push_cast; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : AddChar G ℂ)), h1_val] at hfull_expand
    linarith
  have hcards_ne : v - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ v := by dsimp [v]; exact_mod_cast hv
    linarith
  dsimp [spectralFlatness]
  rw [hcards, hchars_eq]
  simp_rw [hsimp_term, ← Finset.sum_div]
  rw [hsum_erase]
  field_simp

end CharacterSpectra

/-! ### 4. Concrete Prime-Order Orbit Count Witnesses -/

section Witnesses

/-- Verification of the five prime-order multiplier orbit counts `r = 1 + (p - 1) / |U|` in
Table 2 (`\label{tab:twelve}`, lines 355–359): `(223, 3) ↦ 75`, `(283, 3) ↦ 95`,
`(311, 5) ↦ 63`, `(487, 9) ↦ 55`, `(491, 7) ↦ 71`. -/
theorem tableTwelve_prime_orbit_counts :
    1 + (223 - 1) / 3 = 75 ∧ 1 + (283 - 1) / 3 = 95 ∧
      1 + (311 - 1) / 5 = 63 ∧ 1 + (487 - 1) / 9 = 55 ∧ 1 + (491 - 1) / 7 = 71 := by
  decide

end Witnesses

end Papers.arxiv_2610_27175

