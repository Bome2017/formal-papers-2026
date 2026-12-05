module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, "Data
   Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
   Profiles", arXiv:2609.10989 (v1), https://arxiv.org/abs/2609.10989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10989.TwoStepAndSeparation
public import TauCeti.InformationTheory.Coding.InformationSet
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.InformationTheory.Coding.EntropyTail
import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# FCSPC-DP for Pair-Locally Bounded Functions and the Symbol-Pair Weight Function

This module formalizes Section 6 (`\label{sec:classes}`) of Anamika Singh and Abhay Kumar Singh,
*"Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
Profiles"* (`arXiv:2609.10989v1`):

1. **Pair-locally bounded functions and pair-separating colourings**: `funcPairBall` ($B_p^f(x,
   \rho)$), `IsPairLocallyBounded`, `IsPairLocallyBinary`, `IsPairSeparatingColouring`,
   `IsContiguousBlock`, existence of $\rho$-pair-separating $\lambda$-colourings under the
   contiguous-block condition (`exists_colouring_of_isPairLocallyBounded`), and unconditional
   existence of $2$-colourings for $\rho$-pair-locally binary functions
   (`exists_two_colouring_of_isPairLocallyBinary`).
2. **Redundancy bounds for locally bounded and binary functions**: `systematicEncoder`,
   `optRedundancyPair_le_of_colouring`
   ($r_p^f(k, d_d, d_f) \le n - k + N_p(\lambda, d_f - d_d + 1)$),
   `optRedundancyPair_le_of_isPairLocallyBinary`
   ($r_p^f(k, d_d, d_f) \le n - k + d_f - d_d + 1$), and the sharp binary bound
   `optRedundancyPair_le_of_isPairLocallyBinary_sharp`
   ($r_p^f(k, d_d, d_f) \le n - k + d_f - d_d - 1$ for $d_f \ge d_d + 2$, and $r_p^f(k, d_d, d_f)
   \le n - k$ for $d_f \le d_d + 1$).
3. **Asymptotic Gilbert-type bound**: `minLengthHammingConst_le_asymptotic`
   ($N_H(M, D) \le q(D - 1) / (q(1 - \sqrt{\ln D / D}) - 1)$ for $D \ge 10$ and $M \le D^2$)
   and `optRedundancyPair_le_asymptotic`.
4. **The symbol-pair weight function**: exact image characterization `image_bSymbolWeight_fin`
   ($\mathrm{Im}(w_p) = \{0, 2, 3, \dots, k\}$ for $k \ge 3$) and
   `optRedundancyPair_bSymbolWeight_le`
   ($r_p^{w_p}(k, d_d, d_f) \le n - k + N_p(d_f, d_f - d_d + 1)$ for odd $d_d \le d_f$).

## Main declarations

* `Papers.«arxiv-2609.10989».funcPairBall`,
  `Papers.«arxiv-2609.10989».IsPairLocallyBounded`,
  `Papers.«arxiv-2609.10989».IsPairLocallyBinary`,
  `Papers.«arxiv-2609.10989».IsPairSeparatingColouring`,
  `Papers.«arxiv-2609.10989».IsContiguousBlock`,
  `Papers.«arxiv-2609.10989».exists_colouring_of_isPairLocallyBounded`,
  `Papers.«arxiv-2609.10989».exists_two_colouring_of_isPairLocallyBinary`.
* `Papers.«arxiv-2609.10989».systematicEncoder`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_le_of_colouring`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_le_of_isPairLocallyBinary`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_le_of_isPairLocallyBinary_sharp`.
* `Papers.«arxiv-2609.10989».minLengthHammingConst_le_asymptotic`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_le_asymptotic`.
* `Papers.«arxiv-2609.10989».image_bSymbolWeight_fin`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_bSymbolWeight_le`.

## Source correspondence

* `\label{def:function-pair-ball}`: `funcPairBall`.
* `\label{def:pair-bounded}`: `IsPairLocallyBounded`, `IsPairLocallyBinary`.
* `\label{def:pair-colouring}`: `IsPairSeparatingColouring`.
* `\label{lem:contig-block-cond}`: `IsContiguousBlock`,
  `exists_colouring_of_isPairLocallyBounded`.
* `\label{lem:binary-colouring}`: `exists_two_colouring_of_isPairLocallyBinary`.
* `\label{the:locally-red-boun}`: `optRedundancyPair_le_of_colouring`.
* `\label{cor:binary-generic}`: `optRedundancyPair_le_of_isPairLocallyBinary` (via
  `minLengthPairConst_two`).
* `\label{lem:junction}`: `bSymbolDist_add_le_bSymbolDist_append_of_ends_ne` (in `Preliminaries`).
* `\label{lem:pair-locally-binary-fcspcdp}`:
  `optRedundancyPair_le_of_isPairLocallyBinary_sharp`.
* `\label{lem:nh-asymptotic}`: `minLengthHammingConst_le_asymptotic`.
* `\label{cor:locally-asymptotic}`: `optRedundancyPair_le_asymptotic`.
* `\label{lem:pair-weight-fcc}`: `image_bSymbolWeight_fin`, `optRedundancyPair_bSymbolWeight_le`.
-/

@[expose] public section

namespace Papers.arxiv_2609_10989

open TauCeti Finset

/-! ### 1. Pair-Locally Bounded Functions and Pair-Separating Colourings -/

section LocallyBoundedAndColourings

/-- The function pair-ball `B_p^f(x, ρ) = {f(x') : d_p(x, x') ≤ ρ}` of radius `ρ` around
`x : Fin k → F` (`def:function-pair-ball`). -/
def funcPairBall {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (x : Fin k → F) (ρ : ℕ) : Finset β :=
  (bSymbolBall 2 x ρ).image f

/-- Definitional expansion of `funcPairBall`. -/
theorem funcPairBall_def {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (x : Fin k → F) (ρ : ℕ) :
    funcPairBall f x ρ = (bSymbolBall 2 x ρ).image f := rfl

/-- Membership characterization for `funcPairBall`. -/
@[simp, grind =]
theorem mem_funcPairBall {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} {x : Fin k → F} {ρ : ℕ} {y : β} :
    y ∈ funcPairBall f x ρ ↔ ∃ x' : Fin k → F, bSymbolDist 2 x x' ≤ ρ ∧ f x' = y := by
  simp [funcPairBall_def]

/-- Every message `x` maps into its own function pair-ball `funcPairBall f x ρ`. -/
theorem self_mem_funcPairBall {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (x : Fin k → F) (ρ : ℕ) :
    f x ∈ funcPairBall f x ρ :=
  mem_funcPairBall.mpr ⟨x, by simp, rfl⟩

/-- Predicate that `f : (Fin k → F) → β` is `(lam, ρ)`-pair-bounded: every function pair-ball
`B_p^f(x, ρ)` has cardinality at most `lam` (`def:pair-bounded`). -/
def IsPairLocallyBounded {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (lam ρ : ℕ) : Prop :=
  ∀ x : Fin k → F, (funcPairBall f x ρ).card ≤ lam

/-- Definitional expansion of `IsPairLocallyBounded`. -/
theorem isPairLocallyBounded_def {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (lam ρ : ℕ) :
    IsPairLocallyBounded f lam ρ = ∀ x : Fin k → F, (funcPairBall f x ρ).card ≤ lam := rfl

/-- Equivalence characterization of `IsPairLocallyBounded`. -/
@[simp, grind =]
theorem isPairLocallyBounded_iff {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} {lam ρ : ℕ} :
    IsPairLocallyBounded f lam ρ ↔ ∀ x : Fin k → F, (funcPairBall f x ρ).card ≤ lam := Iff.rfl

/-- Predicate that `f : (Fin k → F) → β` is `ρ`-pair-locally binary, i.e. `(2, ρ)`-pair-bounded
(`def:pair-bounded`). -/
def IsPairLocallyBinary {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (ρ : ℕ) : Prop :=
  IsPairLocallyBounded f 2 ρ

/-- Definitional expansion of `IsPairLocallyBinary`. -/
theorem isPairLocallyBinary_def {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    (f : (Fin k → F) → β) (ρ : ℕ) :
    IsPairLocallyBinary f ρ = IsPairLocallyBounded f 2 ρ := rfl

/-- Equivalence characterization of `IsPairLocallyBinary`. -/
@[simp, grind =]
theorem isPairLocallyBinary_iff {k : ℕ} {F β : Type*} [Fintype F] [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} {ρ : ℕ} :
    IsPairLocallyBinary f ρ ↔ IsPairLocallyBounded f 2 ρ := Iff.rfl

/-- Predicate that `col : (Fin k → F) → Fin lam` is a `ρ`-pair-separating `lam`-colouring of
`f`: whenever `d_p(x, y) ≤ ρ` and `f x ≠ f y`, we have `col x ≠ col y` (`def:pair-colouring`). -/
def IsPairSeparatingColouring {k : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (ρ : ℕ) {lam : ℕ} (col : (Fin k → F) → Fin lam) : Prop :=
  ∀ x y : Fin k → F, bSymbolDist 2 x y ≤ ρ → f x ≠ f y → col x ≠ col y

/-- Definitional expansion of `IsPairSeparatingColouring`. -/
theorem isPairSeparatingColouring_def {k : ℕ} {F β : Type*} [DecidableEq F]
    (f : (Fin k → F) → β) (ρ : ℕ) {lam : ℕ} (col : (Fin k → F) → Fin lam) :
    IsPairSeparatingColouring f ρ col =
      ∀ x y : Fin k → F, bSymbolDist 2 x y ≤ ρ → f x ≠ f y → col x ≠ col y := rfl

/-- Equivalence characterization of `IsPairSeparatingColouring`. -/
@[simp, grind =]
theorem isPairSeparatingColouring_iff {k : ℕ} {F β : Type*} [DecidableEq F]
    {f : (Fin k → F) → β} {ρ lam : ℕ} {col : (Fin k → F) → Fin lam} :
    IsPairSeparatingColouring f ρ col ↔
      ∀ x y : Fin k → F, bSymbolDist 2 x y ≤ ρ → f x ≠ f y → col x ≠ col y := Iff.rfl

/-- A subset `S` of a linearly ordered type `α` is a contiguous block (order-convex interval) if
whenever `a, c ∈ S` and `a ≤ b ≤ c`, we also have `b ∈ S`. -/
def IsContiguousBlock {α : Type*} [LinearOrder α] (S : Set α) : Prop :=
  ∀ ⦃a b c : α⦄, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S

/-- Definitional expansion of `IsContiguousBlock`. -/
theorem isContiguousBlock_def {α : Type*} [LinearOrder α] (S : Set α) :
    IsContiguousBlock S = ∀ ⦃a b c : α⦄, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S := rfl

/-- Equivalence characterization of `IsContiguousBlock`. -/
@[simp, grind =]
theorem isContiguousBlock_iff {α : Type*} [LinearOrder α] {S : Set α} :
    IsContiguousBlock S ↔ ∀ ⦃a b c : α⦄, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S := Iff.rfl

private lemma mod_ne_of_lt_of_sub_lt {a b lam : ℕ} (hab : a < b) (hsub : b - a < lam) :
    a % lam ≠ b % lam := by
  intro hmod
  have h1 := Nat.div_add_mod a lam
  have h2 := Nat.div_add_mod b lam
  have hdiv : a / lam < b / lam := by
    by_contra hle
    have hge : b / lam ≤ a / lam := Nat.le_of_not_lt hle
    have hmul : lam * (b / lam) ≤ lam * (a / lam) := Nat.mul_le_mul_left lam hge
    omega
  have hmul : lam * (a / lam + 1) ≤ lam * (b / lam) := Nat.mul_le_mul_left lam hdiv
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- **Lemma (`lem:contig-block-cond`)**: if `f : (Fin k → F) → β` is `(lam, ρ)`-pair-bounded
and `Set.range f` carries a linear order under which every function pair-ball `B_p^f(x, ρ)` is a
contiguous block, then `f` admits a `ρ`-pair-separating `lam`-colouring (given by `rank % lam`).
-/
theorem exists_colouring_of_isPairLocallyBounded {k lam ρ : ℕ} {F β : Type*}
    [Fintype F] [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} (hf : IsPairLocallyBounded f lam ρ)
    [LinearOrder (Set.range f)]
    (hblk : ∀ x : Fin k → F,
      IsContiguousBlock (Subtype.val ⁻¹' (funcPairBall f x ρ : Set β) : Set (Set.range f))) :
    ∃ col : (Fin k → F) → Fin lam, IsPairSeparatingColouring f ρ col := by
  rcases isEmpty_or_nonempty (Fin k → F) with hempty | hne
  · exact ⟨fun x ↦ False.elim (hempty.false x), fun x ↦ False.elim (hempty.false x)⟩
  · obtain ⟨x₀⟩ := hne
    have hlam_pos : 0 < lam :=
      Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨f x₀, self_mem_funcPairBall f x₀ ρ⟩) (hf x₀)
    let im : Finset (Set.range f) := Finset.univ.image (Set.rangeFactorization f)
    let iso : Fin im.card ≃o im := im.orderIsoOfFin rfl
    let rank : (Fin k → F) → ℕ := fun x ↦
      (iso.symm ⟨Set.rangeFactorization f x,
        Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩).1
    have hsep : ∀ u v : Fin k → F, bSymbolDist 2 u v ≤ ρ →
        Set.rangeFactorization f u < Set.rangeFactorization f v →
        rank u % lam ≠ rank v % lam := by
      intro u v huv hlt
      let yu : im := ⟨Set.rangeFactorization f u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      let yv : im := ⟨Set.rangeFactorization f v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
      let iu : Fin im.card := iso.symm yu
      let iv : Fin im.card := iso.symm yv
      have hiu_iv : iu < iv := iso.symm.strictMono (Subtype.mk_lt_mk.mpr hlt)
      have hinj : Function.Injective (fun t : Finset.Icc iu iv ↦ (iso t.1).1.1) := by
        intro t₁ t₂ ht
        exact Subtype.ext (iso.injective (Subtype.ext (Subtype.ext ht)))
      have hmaps : ∀ t ∈ (Finset.Icc iu iv).attach,
          (iso t.1).1.1 ∈ funcPairBall f u ρ := by
        intro t _
        have ht_mem := Finset.mem_Icc.mp t.2
        have hle₁ : Set.rangeFactorization f u ≤ (iso t.1).1 := by
          have h := iso.monotone ht_mem.1
          rw [iso.apply_symm_apply] at h
          exact Subtype.mk_le_mk.mp h
        have hle₂ : (iso t.1).1 ≤ Set.rangeFactorization f v := by
          have h := iso.monotone ht_mem.2
          rw [iso.apply_symm_apply] at h
          exact Subtype.mk_le_mk.mp h
        have hu_mem : Set.rangeFactorization f u ∈
            (Subtype.val ⁻¹' (funcPairBall f u ρ : Set β) : Set (Set.range f)) :=
          self_mem_funcPairBall f u ρ
        have hv_mem : Set.rangeFactorization f v ∈
            (Subtype.val ⁻¹' (funcPairBall f u ρ : Set β) : Set (Set.range f)) :=
          mem_funcPairBall.mpr ⟨v, huv, rfl⟩
        exact hblk u hu_mem hv_mem hle₁ hle₂
      have hcard_le : (Finset.Icc iu iv).card ≤ (funcPairBall f u ρ).card := by
        rw [← Finset.card_attach (s := Finset.Icc iu iv)]
        exact Finset.card_le_card_of_injOn (fun t : Finset.Icc iu iv ↦ (iso t.1).1.1)
          hmaps fun t₁ _ t₂ _ ht ↦ hinj ht
      have hcard_icc : (Finset.Icc iu iv).card = iv.1 + 1 - iu.1 := Fin.card_Icc iu iv
      have hball_le : (funcPairBall f u ρ).card ≤ lam := hf u
      have hiu_val : iu.1 < iv.1 := hiu_iv
      have hiu_eq : iu.1 = rank u := rfl
      have hiv_eq : iv.1 = rank v := rfl
      exact mod_ne_of_lt_of_sub_lt (by omega) (by omega)
    refine ⟨fun x ↦ ⟨rank x % lam, Nat.mod_lt _ hlam_pos⟩, fun x y hxy hfne heq ↦ ?_⟩
    have hmod : rank x % lam = rank y % lam := congrArg Fin.val heq
    have hrne : Set.rangeFactorization f x ≠ Set.rangeFactorization f y := fun h ↦
      hfne (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · exact hsep x y hxy hlt hmod
    · exact hsep y x (bSymbolDist_comm 2 x y ▸ hxy) hgt hmod.symm

/-- **Lemma (`lem:binary-colouring`)**: every `ρ`-pair-locally binary function admits a
`ρ`-pair-separating `2`-colouring, proved unconditionally for any `[DecidableEq β]`. -/
theorem exists_two_colouring_of_isPairLocallyBinary {k ρ : ℕ} {F β : Type*}
    [Fintype F] [DecidableEq F] [DecidableEq β]
    {f : (Fin k → F) → β} (hf : IsPairLocallyBinary f ρ) :
    ∃ col : (Fin k → F) → Fin 2, IsPairSeparatingColouring f ρ col := by
  classical
  let _ : LinearOrder β := IsWellOrder.linearOrder WellOrderingRel
  let col : (Fin k → F) → Fin 2 := fun x ↦
    if f x = (funcPairBall f x ρ).max' ⟨f x, self_mem_funcPairBall f x ρ⟩ then 1 else 0
  refine ⟨col, fun x y hxy hfne ↦ ?_⟩
  have hsub_x : ({f x, f y} : Finset β) ⊆ funcPairBall f x ρ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact self_mem_funcPairBall f x ρ
    · rw [Finset.mem_singleton.mp hz]
      exact mem_funcPairBall.mpr ⟨y, hxy, rfl⟩
  have hsub_y : ({f x, f y} : Finset β) ⊆ funcPairBall f y ρ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact mem_funcPairBall.mpr ⟨x, bSymbolDist_comm 2 x y ▸ hxy, rfl⟩
    · rw [Finset.mem_singleton.mp hz]
      exact self_mem_funcPairBall f y ρ
  have hcard_pair : ({f x, f y} : Finset β).card = 2 := Finset.card_pair hfne
  have heq_x : funcPairBall f x ρ = {f x, f y} :=
    (Finset.eq_of_subset_of_card_le hsub_x (by rw [hcard_pair]; exact hf x)).symm
  have heq_y : funcPairBall f y ρ = {f x, f y} :=
    (Finset.eq_of_subset_of_card_le hsub_y (by rw [hcard_pair]; exact hf y)).symm
  let m : β := ({f x, f y} : Finset β).max' (Finset.insert_nonempty _ _)
  have hmax_x : (funcPairBall f x ρ).max' ⟨f x, self_mem_funcPairBall f x ρ⟩ = m := by
    congr 1
  have hmax_y : (funcPairBall f y ρ).max' ⟨f y, self_mem_funcPairBall f y ρ⟩ = m := by
    congr 1
  have hm_mem : m ∈ ({f x, f y} : Finset β) :=
    Finset.max'_mem ({f x, f y} : Finset β) (Finset.insert_nonempty _ _)
  dsimp only [col]
  rw [hmax_x, hmax_y]
  rcases Finset.mem_insert.mp hm_mem with hmx | hmy
  · have hmy_ne : f y ≠ m := fun h ↦ hfne (h.trans hmx).symm
    simp [hmx.symm, hmy_ne]
  · have hmy_eq : f y = m := (Finset.mem_singleton.mp hmy).symm
    have hmx_ne : f x ≠ m := fun h ↦ hfne (h.trans hmy_eq.symm)
    simp [hmy_eq, hmx_ne]

end LocallyBoundedAndColourings

/-! ### 2. Redundancy Bounds for Pair-Locally Bounded and Binary Functions -/

section LocallyBoundedBounds

private lemma bSymbolDist_comp_finCongr {m n : ℕ} (h : m = n) {α : Type*} [DecidableEq α]
    (u v : Fin n → α) :
    bSymbolDist 2 (u ∘ finCongr h) (v ∘ finCongr h) = bSymbolDist 2 u v := by
  subst h
  rfl

/-- The codeword of `C : LinearCode F (Fin n)` corresponding to message `x : Fin k → F` under the
systematic information set `{i : Fin n | i.1 < k}`. -/
noncomputable def systematicCodeword {k n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (x : Fin k → F) : Fin n → F :=
  (hsys.equiv.symm (fun j : {idx : Fin n | idx.1 < k} ↦ x ⟨j.1.1, j.2⟩) : Fin n → F)

/-- Definitional expansion of `systematicCodeword`. -/
theorem systematicCodeword_def {k n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (x : Fin k → F) :
    systematicCodeword hsys x =
      (hsys.equiv.symm (fun j : {idx : Fin n | idx.1 < k} ↦ x ⟨j.1.1, j.2⟩) : Fin n → F) := rfl

/-- Coordinate evaluation of `systematicCodeword`. -/
@[simp, grind =]
theorem systematicCodeword_apply {k n : ℕ} {F : Type*} [Field F]
    {C : LinearCode F (Fin n)} (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (x : Fin k → F) (i : Fin n) :
    systematicCodeword hsys x i =
      (hsys.equiv.symm (fun j : {idx : Fin n | idx.1 < k} ↦ x ⟨j.1.1, j.2⟩) : Fin n → F) i := rfl

/-- Canonical systematic encoder `(Fin k → F) → (Fin (k + (n - k)) → F)` associated with a
linear code `C : LinearCode F (Fin n)` having the first `k` coordinates as an information set. -/
noncomputable def systematicEncoder {k n : ℕ} {F : Type*} [Field F]
    (hkn : k ≤ n) {C : LinearCode F (Fin n)}
    (hsys : IsInformationSet C {i : Fin n | i.1 < k}) :
    (Fin k → F) → (Fin (k + (n - k)) → F) :=
  fun x ↦ systematicCodeword hsys x ∘ finCongr (Nat.add_sub_of_le hkn)

/-- Definitional expansion of `systematicEncoder`. -/
theorem systematicEncoder_def {k n : ℕ} {F : Type*} [Field F]
    (hkn : k ≤ n) {C : LinearCode F (Fin n)}
    (hsys : IsInformationSet C {i : Fin n | i.1 < k}) (x : Fin k → F) :
    systematicEncoder hkn hsys x =
      systematicCodeword hsys x ∘ finCongr (Nat.add_sub_of_le hkn) := rfl

/-- Coordinate evaluation of `systematicEncoder`. -/
@[simp, grind =]
theorem systematicEncoder_apply {k n : ℕ} {F : Type*} [Field F]
    (hkn : k ≤ n) {C : LinearCode F (Fin n)}
    (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (x : Fin k → F) (i : Fin (k + (n - k))) :
    systematicEncoder hkn hsys x i =
      systematicCodeword hsys x (finCongr (Nat.add_sub_of_le hkn) i) := rfl

/-- `systematicEncoder` is a systematic encoding. -/
theorem isSystematicEncoding_systematicEncoder {k n : ℕ} {F : Type*} [Field F]
    (hkn : k ≤ n) {C : LinearCode F (Fin n)}
    (hsys : IsInformationSet C {i : Fin n | i.1 < k}) :
    IsSystematicEncoding (systematicEncoder hkn hsys) := by
  intro x i
  rw [systematicEncoder_apply, systematicCodeword]
  have hidx : finCongr (Nat.add_sub_of_le hkn) (Fin.castAdd (n - k) i) =
      ⟨i.1, i.2.trans_le hkn⟩ := Fin.ext rfl
  rw [hidx]
  exact hsys.equiv_symm_apply (fun j : {idx : Fin n | idx.1 < k} ↦ x ⟨j.1.1, j.2⟩)
    ⟨⟨i.1, i.2.trans_le hkn⟩, i.2⟩

private lemma systematicEncoder_eq_append {k n : ℕ} {F : Type*} [Field F]
    (hkn : k ≤ n) {C : LinearCode F (Fin n)}
    (hsys : IsInformationSet C {i : Fin n | i.1 < k}) (x : Fin k → F) :
    systematicEncoder hkn hsys x =
      Fin.append x (fun j : Fin (n - k) ↦ systematicEncoder hkn hsys x (Fin.natAdd k j)) := by
  ext idx
  by_cases h : idx.1 < k
  · have hidx : idx = Fin.castAdd (n - k) ⟨idx.1, h⟩ := Fin.ext rfl
    conv_lhs => rw [hidx]
    conv_rhs => rw [hidx]
    rw [Fin.append_left, isSystematicEncoding_systematicEncoder hkn hsys]
  · have hr : idx.1 - k < n - k := by have := idx.2; omega
    have hidx : idx = Fin.natAdd k ⟨idx.1 - k, hr⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [hidx]
    conv_rhs => rw [hidx]
    rw [Fin.append_right]

private lemma bSymbolDist_le_bSymbolDist_systematicEncoder {k n : ℕ} {F : Type*}
    [Field F] [DecidableEq F] (hk : 1 ≤ k) (hkn : k ≤ n) {C : LinearCode F (Fin n)}
    (hsys : IsInformationSet C {i : Fin n | i.1 < k}) (x y : Fin k → F) :
    bSymbolDist 2 x y ≤
      bSymbolDist 2 (systematicEncoder hkn hsys x) (systematicEncoder hkn hsys y) := by
  rw [systematicEncoder_eq_append hkn hsys x, systematicEncoder_eq_append hkn hsys y]
  exact bSymbolDist_le_bSymbolDist_append hk x y _ _

private lemma minPairDist_le_bSymbolDist_systematicEncoder {k n : ℕ} {F : Type*}
    [Field F] [DecidableEq F] (hkn : k ≤ n) {C : LinearCode F (Fin n)}
    (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    {x y : Fin k → F} (hxy : x ≠ y) :
    bSymbolMinDist 2 (C : Set (Fin n → F)) ≤
      bSymbolDist 2 (systematicEncoder hkn hsys x) (systematicEncoder hkn hsys y) := by
  have henc_ne : systematicEncoder hkn hsys x ≠ systematicEncoder hkn hsys y :=
    (isSystematicEncoding_systematicEncoder hkn hsys).injective.ne hxy
  have hcw_ne : systematicCodeword hsys x ≠ systematicCodeword hsys y := by
    intro heq
    apply henc_ne
    ext i
    simp only [systematicEncoder_apply, heq]
  have hx_mem : systematicCodeword hsys x ∈ (C : Set (Fin n → F)) :=
    (hsys.equiv.symm (fun j : {idx : Fin n | idx.1 < k} ↦ x ⟨j.1.1, j.2⟩)).2
  have hy_mem : systematicCodeword hsys y ∈ (C : Set (Fin n → F)) :=
    (hsys.equiv.symm (fun j : {idx : Fin n | idx.1 < k} ↦ y ⟨j.1.1, j.2⟩)).2
  simp only [systematicEncoder_def]
  rw [bSymbolDist_comp_finCongr]
  exact bSymbolMinDist_le hx_mem hy_mem hcw_ne

private lemma isSystematicEncoding_append_finCongr {k r₁ r₂ : ℕ} {F : Type*}
    {c : (Fin k → F) → (Fin (k + r₁) → F)} (hc : IsSystematicEncoding c)
    (p : (Fin k → F) → (Fin r₂ → F)) :
    IsSystematicEncoding (fun x ↦
      (Fin.append (c x) (p x)) ∘ finCongr (Nat.add_assoc k r₁ r₂).symm) := by
  intro x i
  have hidx : finCongr (Nat.add_assoc k r₁ r₂).symm (Fin.castAdd (r₁ + r₂) i) =
      Fin.castAdd r₂ (Fin.castAdd r₁ i) := Fin.ext rfl
  simp only [Function.comp_apply, hidx, Fin.append_left]
  exact hc x i

private lemma optRedundancyPair_le_of_colouring_aux {k n lam d_d d_f : ℕ} {F β : Type*}
    [Field F] [DecidableEq F] (hkn : k ≤ n) (hdf1 : 1 ≤ d_f) (hdf : d_d < d_f)
    {f : (Fin k → F) → β} {col : (Fin k → F) → Fin lam}
    (hcol : IsPairSeparatingColouring f (d_f - 1) col)
    (C : LinearCode F (Fin n)) (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (hd : d_d ≤ bSymbolMinDist 2 (C : Set (Fin n → F))) :
    optRedundancyPair F f d_d d_f ≤ n - k + minLengthPairConst F lam (d_f - d_d + 1) := by
  let d₀ := d_f - d_d + 1
  obtain ⟨p₀, hp₀⟩ := exists_isPairDistCode_eq (F := F) lam d₀
  let r₀ := minLengthPairConst F lam d₀
  let enc : (Fin k → F) → (Fin (k + (n - k + r₀)) → F) :=
    fun x ↦ (Fin.append (systematicEncoder hkn hsys x) (p₀ (col x))) ∘
      finCongr (Nat.add_assoc k (n - k) r₀).symm
  refine optRedundancyPair_le (enc := enc)
    ⟨isSystematicEncoding_append_finCongr (isSystematicEncoding_systematicEncoder hkn hsys)
      (fun x ↦ p₀ (col x)), ?_, ?_⟩
  · intro x y hxy
    have hk : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      exact hxy (Subsingleton.elim x y)
    dsimp only [enc]
    rw [bSymbolDist_comp_finCongr]
    have hmono := bSymbolDist_le_bSymbolDist_append (by omega : 1 ≤ k + (n - k))
      (systematicEncoder hkn hsys x) (systematicEncoder hkn hsys y) (p₀ (col x)) (p₀ (col y))
    have hmin := minPairDist_le_bSymbolDist_systematicEncoder hkn hsys hxy
    omega
  · intro x y hfxy
    have hxy : x ≠ y := fun h ↦ hfxy (congrArg f h)
    have hk : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      exact hxy (Subsingleton.elim x y)
    dsimp only [enc]
    rw [bSymbolDist_comp_finCongr]
    by_cases hfar : d_f ≤ bSymbolDist 2 x y
    · have hsys_dist := bSymbolDist_le_bSymbolDist_systematicEncoder hk hkn hsys x y
      have hmono := bSymbolDist_le_bSymbolDist_append (by omega : 1 ≤ k + (n - k))
        (systematicEncoder hkn hsys x) (systematicEncoder hkn hsys y) (p₀ (col x)) (p₀ (col y))
      omega
    · have hnear : bSymbolDist 2 x y ≤ d_f - 1 := by omega
      have hcol_ne : col x ≠ col y := hcol x y hnear hfxy
      have hp_dist : d₀ ≤ bSymbolDist 2 (p₀ (col x)) (p₀ (col y)) := hp₀.2 _ _ hcol_ne
      have hc_dist : d_d ≤ bSymbolDist 2 (systematicEncoder hkn hsys x)
          (systematicEncoder hkn hsys y) :=
        hd.trans (minPairDist_le_bSymbolDist_systematicEncoder hkn hsys hxy)
      have hlow := le_bSymbolDist_append_add_one
        (systematicEncoder hkn hsys x) (systematicEncoder hkn hsys y) (p₀ (col x)) (p₀ (col y))
      omega

/-- **Theorem (`the:locally-red-boun`)**: if `f : (Fin k → F) → β` admits a
`(d_f - 1)`-pair-separating `lam`-colouring, `1 ≤ d_d < d_f`, and `C : LinearCode F (Fin n)` is a
systematic linear `[n, k]_q` code with `d_p(C) ≥ d_d`, then
`optRedundancyPair F f d_d d_f ≤ n - k + minLengthPairConst F lam (d_f - d_d + 1)`. -/
theorem optRedundancyPair_le_of_colouring {k n lam d_d d_f : ℕ} {F β : Type*}
    [Field F] [DecidableEq F] (hkn : k ≤ n) (hdd : 1 ≤ d_d) (hdf : d_d < d_f)
    {f : (Fin k → F) → β} {col : (Fin k → F) → Fin lam}
    (hcol : IsPairSeparatingColouring f (d_f - 1) col)
    (C : LinearCode F (Fin n)) (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (hd : d_d ≤ bSymbolMinDist 2 (C : Set (Fin n → F))) :
    optRedundancyPair F f d_d d_f ≤ n - k + minLengthPairConst F lam (d_f - d_d + 1) :=
  optRedundancyPair_le_of_colouring_aux hkn (Nat.le_of_lt (Nat.lt_of_le_of_lt hdd hdf))
    hdf hcol C hsys hd

/-- **Corollary (`cor:binary-generic`)**: if `f : (Fin k → F) → β` is `(d_f - 1)`-pair-locally
binary, `d_d < d_f`, and `C : LinearCode F (Fin n)` is a systematic linear `[n, k]_q` code with
`d_p(C) ≥ d_d`, then `optRedundancyPair F f d_d d_f ≤ n - k + d_f - d_d + 1`. -/
theorem optRedundancyPair_le_of_isPairLocallyBinary {k n d_d d_f : ℕ} {F β : Type*}
    [Field F] [Fintype F] [DecidableEq F] [DecidableEq β]
    (hkn : k ≤ n) (hdf : d_d < d_f)
    {f : (Fin k → F) → β} (hf : IsPairLocallyBinary f (d_f - 1))
    (C : LinearCode F (Fin n)) (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (hd : d_d ≤ bSymbolMinDist 2 (C : Set (Fin n → F))) :
    optRedundancyPair F f d_d d_f ≤ n - k + d_f - d_d + 1 := by
  obtain ⟨col, hcol⟩ := exists_two_colouring_of_isPairLocallyBinary hf
  have hle := optRedundancyPair_le_of_colouring_aux hkn
    (Nat.lt_of_le_of_lt (Nat.zero_le d_d) hdf) hdf hcol C hsys hd
  rw [minLengthPairConst_two (by omega)] at hle
  omega

private lemma bSymbolDist_const_zero_one {L : ℕ} {F : Type*} [Field F] [DecidableEq F] :
    bSymbolDist 2 (fun _ : Fin L ↦ (1 : F)) (fun _ : Fin L ↦ (0 : F)) = L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [bSymbolDist_def, hammingDist]
  · have : NeZero L := ⟨Nat.ne_of_gt hL⟩
    rw [bSymbolDist_def, hammingDist]
    have hfilt : (Finset.univ.filter fun t : Fin L ↦
        bSymbolRead 2 L (fun _ ↦ (1 : F)) t ≠ bSymbolRead 2 L (fun _ ↦ (0 : F)) t) =
        Finset.univ := by
      refine Finset.filter_eq_self.mpr fun t _ heq ↦ ?_
      have h0 := congrFun heq 0
      rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at h0
      exact one_ne_zero h0
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- **Proposition (`lem:pair-locally-binary-fcspcdp`)**: let `f : (Fin k → F) → β` be
`(d_f - 1)`-pair-locally binary and let `C : LinearCode F (Fin n)` be a systematic linear
`[n, k]_q` code with `d_p(C) ≥ d_d + 1`.
1. If `d_d + 2 ≤ d_f`, then `optRedundancyPair F f d_d d_f ≤ n - k + d_f - d_d - 1`.
2. If `d_f ≤ d_d + 1`, then `C` itself is an `(f : d_d, d_f)_p`-FCSPC-DP and
   `optRedundancyPair F f d_d d_f ≤ n - k`. -/
theorem optRedundancyPair_le_of_isPairLocallyBinary_sharp {k n d_d d_f : ℕ} {F β : Type*}
    [Field F] [Fintype F] [DecidableEq F] [DecidableEq β]
    (hkn : k ≤ n) {f : (Fin k → F) → β} (hf : IsPairLocallyBinary f (d_f - 1))
    (C : LinearCode F (Fin n)) (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (hd : d_d + 1 ≤ bSymbolMinDist 2 (C : Set (Fin n → F))) :
    (d_d + 2 ≤ d_f → optRedundancyPair F f d_d d_f ≤ n - k + d_f - d_d - 1) ∧
      (d_f ≤ d_d + 1 →
        IsFCSPCDP f d_d d_f (systematicEncoder hkn hsys) ∧
          optRedundancyPair F f d_d d_f ≤ n - k) := by
  refine ⟨fun hdf ↦ ?_, fun hdf ↦ ?_⟩
  · have hL : 1 ≤ d_f - d_d - 1 := by omega
    let L := d_f - d_d - 1
    obtain ⟨col, hcol⟩ := exists_two_colouring_of_isPairLocallyBinary hf
    let p : (Fin k → F) → (Fin L → F) := fun x _ ↦ if col x = 1 then 1 else 0
    let enc : (Fin k → F) → (Fin (k + (n - k + L)) → F) :=
      fun x ↦ (Fin.append (systematicEncoder hkn hsys x) (p x)) ∘
        finCongr (Nat.add_assoc k (n - k) L).symm
    have henc : IsFCSPCDP f d_d d_f enc := by
      refine ⟨isSystematicEncoding_append_finCongr
        (isSystematicEncoding_systematicEncoder hkn hsys) p, ?_, ?_⟩
      · intro x y hxy
        have hk : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          subst hk_eq
          exact hxy (Subsingleton.elim x y)
        dsimp only [enc]
        rw [bSymbolDist_comp_finCongr]
        have hmono := bSymbolDist_le_bSymbolDist_append (by omega : 1 ≤ k + (n - k))
          (systematicEncoder hkn hsys x) (systematicEncoder hkn hsys y) (p x) (p y)
        have hmin := minPairDist_le_bSymbolDist_systematicEncoder hkn hsys hxy
        omega
      · intro x y hfxy
        have hxy : x ≠ y := fun h ↦ hfxy (congrArg f h)
        have hk : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          subst hk_eq
          exact hxy (Subsingleton.elim x y)
        dsimp only [enc]
        rw [bSymbolDist_comp_finCongr]
        by_cases hfar : d_f ≤ bSymbolDist 2 x y
        · have hsys_dist := bSymbolDist_le_bSymbolDist_systematicEncoder hk hkn hsys x y
          have hmono := bSymbolDist_le_bSymbolDist_append (by omega : 1 ≤ k + (n - k))
            (systematicEncoder hkn hsys x) (systematicEncoder hkn hsys y) (p x) (p y)
          omega
        · have hnear : bSymbolDist 2 x y ≤ d_f - 1 := by omega
          have hcol_ne : col x ≠ col y := hcol x y hnear hfxy
          have hp_ne : ∀ j : Fin L, p x j ≠ p y j := fun j ↦ by
            dsimp only [p]
            have hx2 : col x = 0 ∨ col x = 1 := by omega
            have hy2 : col y = 0 ∨ col y = 1 := by omega
            rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1
            · exact absurd (hx0.trans hy0.symm) hcol_ne
            · simp [hx0, hy1, zero_ne_one]
            · simp [hx1, hy0, one_ne_zero]
            · exact absurd (hx1.trans hy1.symm) hcol_ne
          have hp_dist : bSymbolDist 2 (p x) (p y) = L := by
            have hx2 : col x = 0 ∨ col x = 1 := by omega
            have hy2 : col y = 0 ∨ col y = 1 := by omega
            rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1
            · exact absurd (hx0.trans hy0.symm) hcol_ne
            · have hpx : p x = fun _ ↦ (0 : F) := funext fun _ ↦ by simp [p, hx0]
              have hpy : p y = fun _ ↦ (1 : F) := funext fun _ ↦ by simp [p, hy1]
              rw [hpx, hpy, bSymbolDist_comm]
              exact bSymbolDist_const_zero_one
            · have hpx : p x = fun _ ↦ (1 : F) := funext fun _ ↦ by simp [p, hx1]
              have hpy : p y = fun _ ↦ (0 : F) := funext fun _ ↦ by simp [p, hy0]
              rw [hpx, hpy]
              exact bSymbolDist_const_zero_one
            · exact absurd (hx1.trans hy1.symm) hcol_ne
          have hjunc := bSymbolDist_add_le_bSymbolDist_append_of_ends_ne hL
            (systematicEncoder hkn hsys x) (systematicEncoder hkn hsys y) (p x) (p y)
            (hp_ne ⟨0, hL⟩) (hp_ne ⟨L - 1, Nat.sub_lt hL one_pos⟩)
          have hc_dist : d_d + 1 ≤ bSymbolDist 2 (systematicEncoder hkn hsys x)
              (systematicEncoder hkn hsys y) :=
            hd.trans (minPairDist_le_bSymbolDist_systematicEncoder hkn hsys hxy)
          omega
    exact (optRedundancyPair_le henc).trans (by omega)
  · have henc : IsFCSPCDP f d_d d_f (systematicEncoder hkn hsys) := by
      refine ⟨isSystematicEncoding_systematicEncoder hkn hsys, ?_, ?_⟩
      · intro x y hxy
        have hmin := minPairDist_le_bSymbolDist_systematicEncoder hkn hsys hxy
        omega
      · intro x y hfxy
        have hmin := minPairDist_le_bSymbolDist_systematicEncoder hkn hsys
          (fun h ↦ hfxy (congrArg f h))
        omega
    exact ⟨henc, optRedundancyPair_le henc⟩

end LocallyBoundedBounds

/-! ### 3. Asymptotic Gilbert-Type Bound and Corollary -/

section AsymptoticBounds

private lemma log_ten_gt : (2.3 : ℝ) < Real.log 10 := by
  have hexp : Real.exp 23 < (10 : ℝ) ^ 10 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpow : Real.exp 1 ^ 23 < (2.7182818286 : ℝ) ^ 23 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    exact hpow.trans (by norm_num)
  have hlog : (23 : ℝ) < Real.log ((10 : ℝ) ^ 10) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma log_ten_lt : Real.log 10 < (5 : ℝ) / 2 := by
  have hexp : (10 : ℝ) ^ 2 < Real.exp 5 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    exact lt_trans (by norm_num) hpow
  have hlog : Real.log ((10 : ℝ) ^ 2) < 5 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma log_lt_div_four {D : ℕ} (hD : 10 ≤ D) : Real.log (D : ℝ) < (D : ℝ) / 4 := by
  let h : ℝ → ℝ := fun x ↦ x / 4 - Real.log x
  have hcont : ContinuousOn h (Set.Ici 10) := by
    refine ContinuousOn.sub (continuousOn_id.div_const 4) (Real.continuousOn_log.mono ?_)
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hx))
  have hd : ∀ x ∈ interior (Set.Ici (10 : ℝ)), HasDerivAt h (1 / 4 - 1 / x) x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ y / 4) (1 / 4) x := (hasDerivAt_id x).div_const 4
    have h2 : HasDerivAt Real.log (1 / x) x := by simpa [one_div] using Real.hasDerivAt_log hx0
    exact h1.sub h2
  have hdiff : DifferentiableOn ℝ h (interior (Set.Ici 10)) := fun x hx ↦
    (hd x hx).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici (10 : ℝ)), 0 ≤ deriv h x := by
    intro x hx
    rw [(hd x hx).deriv]
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hinv : 1 / x ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hx.le
    linarith
  have hmono : MonotoneOn h (Set.Ici 10) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 10) hcont hdiff hderiv
  have h10_le : h 10 ≤ h (D : ℝ) := hmono (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by exact_mod_cast hD)) (by exact_mod_cast hD)
  dsimp only [h] at h10_le
  linarith [log_ten_lt]

private lemma kl_quadratic_bound {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 * (δ - p) ^ 2 ≤ δ * Real.log (δ / p) + (1 - δ) * Real.log ((1 - δ) / (1 - p)) := by
  let g : ℝ → ℝ := fun x ↦
    x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) - 2 * (x - p) ^ 2
  let g' : ℝ → ℝ := fun x ↦
    Real.log (x / p) - Real.log ((1 - x) / (1 - p)) - 4 * (x - p)
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1mp_ne : 1 - p ≠ 0 := h1mp_pos.ne'
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hxp : x / p ≠ 0 := div_ne_zero hx0 hp_ne
    have h1mxp : (1 - x) / (1 - p) ≠ 0 := div_ne_zero h1mx h1mp_ne
    have d1 : HasDerivAt (fun y : ℝ ↦ y / p) (1 / p) x := (hasDerivAt_id x).div_const p
    have d2 : HasDerivAt (fun y : ℝ ↦ Real.log (y / p)) ((1 / p) / (x / p)) x := d1.log hxp
    have d3 : HasDerivAt (fun y : ℝ ↦ y * Real.log (y / p))
        (1 * Real.log (x / p) + x * ((1 / p) / (x / p))) x := (hasDerivAt_id x).mul d2
    have d4 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have d5 : HasDerivAt (fun y : ℝ ↦ (1 - y) / (1 - p)) (-1 / (1 - p)) x := d4.div_const (1 - p)
    have d6 : HasDerivAt (fun y : ℝ ↦ Real.log ((1 - y) / (1 - p)))
        ((-1 / (1 - p)) / ((1 - x) / (1 - p))) x := d5.log h1mxp
    have d7 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log ((1 - y) / (1 - p)))
        ((-1) * Real.log ((1 - x) / (1 - p)) +
          (1 - x) * ((-1 / (1 - p)) / ((1 - x) / (1 - p)))) x := d4.mul d6
    have d8 : HasDerivAt (fun y : ℝ ↦ 2 * (y - p) ^ 2) (4 * (x - p)) x := by
      have dsub : HasDerivAt (fun y : ℝ ↦ y - p) 1 x :=
        ((hasDerivAt_id x).sub_const p).congr_deriv (by ring)
      have dsq : HasDerivAt (fun y : ℝ ↦ (y - p) ^ 2) (2 * (x - p) ^ 1 * 1) x := dsub.pow 2
      exact (dsq.const_mul 2).congr_deriv (by ring)
    refine ((d3.add d7).sub d8).congr_deriv ?_
    dsimp only [g']
    field_simp [hx0, h1mx, hp_ne, h1mp_ne]
    ring
  have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' (((1 / p) / (x / p)) - ((-1 / (1 - p)) / ((1 - x) / (1 - p))) - 4) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have d1 : HasDerivAt (fun y : ℝ ↦ Real.log (y / p)) ((1 / p) / (x / p)) x :=
      ((hasDerivAt_id x).div_const p).log (div_ne_zero hx0 hp_ne)
    have d2 : HasDerivAt (fun y : ℝ ↦ Real.log ((1 - y) / (1 - p)))
        ((-1 / (1 - p)) / ((1 - x) / (1 - p))) x := by
      have dsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (dsub.div_const (1 - p)).log (div_ne_zero h1mx h1mp_ne)
    have d3 : HasDerivAt (fun y : ℝ ↦ 4 * (y - p)) 4 x := by
      have dsub : HasDerivAt (fun y : ℝ ↦ y - p) 1 x :=
        ((hasDerivAt_id x).sub_const p).congr_deriv (by ring)
      exact (dsub.const_mul 4).congr_deriv (by ring)
    exact (d1.sub d2).sub d3
  have hg'_mono : MonotoneOn g' (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (by fun_prop)
      · exact Real.continuousOn_log.comp (continuousOn_id.div_const p) fun x hx ↦
          div_ne_zero hx.1.ne' hp_ne
      · exact Real.continuousOn_log.comp
          ((continuousOn_const.sub continuousOn_id).div_const (1 - p))
          fun x hx ↦ div_ne_zero (sub_pos.mpr hx.2).ne' h1mp_ne
    · rw [interior_Ioo] at hx
      exact (hg'_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      rw [(hg'_deriv x hx).deriv]
      have hid : ((1 / p) / (x / p)) - ((-1 / (1 - p)) / ((1 - x) / (1 - p))) - 4 =
          (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp [hx0, h1mx, hp_ne, h1mp_ne]
        ring
      rw [hid]
      exact div_nonneg (sq_nonneg _) (mul_pos hx.1 (sub_pos.mpr hx.2)).le
  have hgp : g p = 0 := by simp [g, hp_ne, h1mp_ne]
  have hg'p : g' p = 0 := by simp [g', hp_ne, h1mp_ne]
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hg_cont : ContinuousOn g (Set.Ioo 0 1) := fun x hx ↦
    (hg_deriv x hx).continuousAt.continuousWithinAt
  suffices 0 ≤ g δ by dsimp only [g] at this; linarith
  rcases le_total δ p with hle | hle
  · have hanti : AntitoneOn g (Set.Ioc 0 p) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 p)
        (hg_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hp1⟩) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Ioc] at hx
        exact (hg_deriv x ⟨hx.1, hx.2.trans hp1⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hx
        have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hp1⟩
        rw [(hg_deriv x hx_mem).deriv, ← hg'p]
        exact hg'_mono hx_mem hp_mem hx.2.le
    rw [← hgp]
    exact hanti ⟨hδ0, hle⟩ ⟨hp0, le_rfl⟩ hle
  · have hmono : MonotoneOn g (Set.Ico p 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico p 1)
        (hg_cont.mono fun x hx ↦ ⟨hp0.trans_le hx.1, hx.2⟩) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Ico] at hx
        exact (hg_deriv x ⟨hp0.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Ico] at hx
        have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0.trans hx.1, hx.2⟩
        rw [(hg_deriv x hx_mem).deriv, ← hg'p]
        exact hg'_mono hp_mem hx_mem hx.1.le
    rw [← hgp]
    exact hmono ⟨le_rfl, hp1⟩ ⟨hle, hδ1⟩ hle

private lemma mul_one_sub_qaryEntropyBase_eq_kl {q : ℕ} (hq : 2 ≤ q) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (q : ℝ) * (1 - Real.qaryEntropyBase q δ) =
      δ * Real.log (δ / (1 - 1 / (q : ℝ))) +
        (1 - δ) * Real.log ((1 - δ) / (1 - (1 - 1 / (q : ℝ)))) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  have hlogq : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hp_eq : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hq0.ne']
  have h1mp_eq : 1 - ((q : ℝ) - 1) / (q : ℝ) = 1 / (q : ℝ) := by
    field_simp [hq0.ne']
    ring
  rw [Real.qaryEntropyBase_eq_logb, hp_eq, h1mp_eq,
    Real.log_div hδ0.ne' (div_pos hq1 hq0).ne', Real.log_div hq1.ne' hq0.ne',
    Real.log_div h1mδ.ne' (one_div_pos.mpr hq0).ne', one_div, Real.log_inv]
  simp only [Real.logb]
  field_simp [hlogq]
  ring

private lemma quad_shift_le {p a x y : ℝ} (hpa : 0 < a) (hp : 0 < p) (hx_low : a / p < x)
    (hxy : x ≤ y) :
    x * (p - a / x) ^ 2 ≤ y * (p - a / y) ^ 2 := by
  have hx0 : 0 < x := lt_trans (div_pos hpa hp) hx_low
  have hy0 : 0 < y := hx0.trans_le hxy
  have hsub : y * (p - a / y) ^ 2 - x * (p - a / x) ^ 2 =
      (y - x) * (p ^ 2 - a ^ 2 / (x * y)) := by
    field_simp [hx0.ne', hy0.ne']
    ring
  have hap : a < p * x := by
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp hx_low
  have hsq : a ^ 2 < p ^ 2 * (x * y) := by
    have h1 : a ^ 2 < (p * x) ^ 2 := sq_lt_sq' (by nlinarith) hap
    have h2 : (p * x) ^ 2 ≤ p ^ 2 * (x * y) := by
      rw [mul_pow]
      nlinarith [sq_nonneg p]
    exact h1.trans_le h2
  have hpos2 : 0 < p ^ 2 - a ^ 2 / (x * y) := by
    rw [sub_pos, div_lt_iff₀ (mul_pos hx0 hy0)]
    exact hsq
  linarith [mul_nonneg (sub_nonneg.mpr hxy) hpos2.le]

/-- **Lemma (`lem:nh-asymptotic`, Singh et al. 2025, Lem. 10)**: for any finite field `F` of size
`q = Fintype.card F`, `10 ≤ D`, and `M ≤ D ^ 2`,
`(minLengthHammingConst F M D : ℝ) ≤ q * (D - 1) / (q * (1 - Real.sqrt (Real.log D / D)) - 1)`. -/
theorem minLengthHammingConst_le_asymptotic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {M D : ℕ} (hD : 10 ≤ D) (hM : M ≤ D ^ 2) :
    (minLengthHammingConst F M D : ℝ) ≤
      (Fintype.card F : ℝ) * ((D : ℝ) - 1) /
        ((Fintype.card F : ℝ) * (1 - Real.sqrt (Real.log (D : ℝ) / (D : ℝ))) - 1) := by
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hD_pos : (0 : ℝ) < D := by positivity
  have hD1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (10 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hlog_gt2 : 2 < Real.log (D : ℝ) := by
    have hle : Real.log 10 ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hD)
    linarith [log_ten_gt]
  have hlog_lt : Real.log (D : ℝ) < (D : ℝ) / 4 := log_lt_div_four hD
  let eps : ℝ := Real.sqrt (Real.log (D : ℝ) / (D : ℝ))
  have heps_pos : 0 < eps := Real.sqrt_pos.mpr (div_pos (by linarith) hD_pos)
  have heps_sq : eps ^ 2 = Real.log (D : ℝ) / (D : ℝ) :=
    Real.sq_sqrt (div_pos (by linarith) hD_pos).le
  have heps_lt_half : eps < 1 / 2 := by
    have hsq : eps ^ 2 < (1 / 2) ^ 2 := by
      rw [heps_sq, div_lt_iff₀ hD_pos]
      linarith
    exact (abs_lt_of_sq_lt_sq' hsq (by norm_num)).2
  let p : ℝ := 1 - 1 / (q : ℝ)
  have hp_ge : (1 / 2 : ℝ) ≤ p := by
    have hq_ge : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq_ge
    linarith
  have hp_lt1 : p < 1 := by linarith [show 0 < 1 / (q : ℝ) by positivity]
  have hp_pos : 0 < p := by linarith
  have hpme_pos : 0 < p - eps := by linarith
  have hpme_lt1 : p - eps < 1 := by linarith
  let X : ℝ := ((D : ℝ) - 1) / (p - eps)
  have hX_eq : X = (q : ℝ) * ((D : ℝ) - 1) /
      ((q : ℝ) * (1 - Real.sqrt (Real.log (D : ℝ) / (D : ℝ))) - 1) := by
    dsimp only [X, p, eps]
    field_simp [hq_pos.ne']
    ring
  rw [← hX_eq]
  have hDe_gt : 4 < ((D : ℝ) - 1) * eps := by
    have hD10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
    have hsq : 16 < (((D : ℝ) - 1) * eps) ^ 2 := by
      rw [mul_pow, heps_sq, ← mul_div_assoc]
      have hnum : 16 * (D : ℝ) < ((D : ℝ) - 1) ^ 2 * Real.log (D : ℝ) := by
        have h1 : 8 * (D : ℝ) ≤ ((D : ℝ) - 1) ^ 2 := by nlinarith
        nlinarith
      exact (lt_div_iff₀ hD_pos).mpr hnum
    nlinarith [mul_pos hD1_pos heps_pos]
  have hX_sub_low : ((D : ℝ) - 1) / p < X - 1 := by
    have hdiff : X - ((D : ℝ) - 1) / p = ((D : ℝ) - 1) * eps / (p * (p - eps)) := by
      dsimp only [X]
      field_simp [hpme_pos.ne', hp_pos.ne']
      ring
    have hden_lt1 : p * (p - eps) < 1 := by nlinarith
    have h1 : 1 < ((D : ℝ) - 1) * eps / (p * (p - eps)) := by
      rw [one_lt_div (mul_pos hp_pos hpme_pos)]
      linarith
    linarith
  have hX_gt_D_add_one : (D : ℝ) + 1 < X := by
    have hmul_lt : ((D : ℝ) + 1) * (1 - eps) < (D : ℝ) - 1 := by
      nlinarith [show 0 < eps by exact heps_pos]
    have h1 : (D : ℝ) + 1 < ((D : ℝ) - 1) / (1 - eps) :=
      (lt_div_iff₀ (by linarith : 0 < 1 - eps)).mpr hmul_lt
    have hX_ge : ((D : ℝ) - 1) / (1 - eps) ≤ X :=
      div_le_div_of_nonneg_left hD1_pos.le hpme_pos (by linarith)
    exact h1.trans_le hX_ge
  let N : ℕ := ⌊X⌋₊
  have hN_gt : X - 1 < (N : ℝ) := Nat.sub_one_lt_floor X
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hDN : D ≤ N := by
    have hlt : (D : ℝ) < (N : ℝ) := by linarith
    exact (Nat.cast_lt.mp hlt).le
  have hN_pos : 1 ≤ N := by omega
  let δ : ℝ := ((D : ℝ) - 1) / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos hD1_pos (by positivity)
  have hδ_lt_p : δ < p := (div_lt_iff₀ (by positivity)).mpr (by
    have h1 := (div_lt_iff₀ hp_pos).mp (hX_sub_low.trans hN_gt)
    linarith)
  have hδ_lt1 : δ < 1 := hδ_lt_p.trans hp_lt1
  have hquad : Real.log (D : ℝ) ≤ (N : ℝ) * (p - δ) ^ 2 := by
    have hmono := quad_shift_le hD1_pos hp_pos hX_sub_low hN_gt.le
    have hXm1_pos : 0 < X - 1 := by linarith
    have hD1_eq : (D : ℝ) - 1 = X * (p - eps) := by
      dsimp only [X]
      field_simp [hpme_pos.ne']
    have hnum_eq : (X - 1) * p - ((D : ℝ) - 1) = X * eps - p := by
      rw [hD1_eq]
      ring
    have hXe_gt : p < X * eps := by
      have h1 : 1 < ((D : ℝ) - 1) * eps := by linarith
      have h2 : ((D : ℝ) - 1) * eps ≤ X * eps := by
        have : (D : ℝ) - 1 ≤ X := by linarith
        exact mul_le_mul_of_nonneg_right this heps_pos.le
      linarith
    have hlow1 : (X * eps - p) ^ 2 / X ≤ (X - 1) * (p - ((D : ℝ) - 1) / (X - 1)) ^ 2 := by
      have hid : (X - 1) * (p - ((D : ℝ) - 1) / (X - 1)) ^ 2 = (X * eps - p) ^ 2 / (X - 1) := by
        rw [← hnum_eq]
        field_simp [hXm1_pos.ne']
      rw [hid]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hXm1_pos (by linarith)
    have hlow2 : X * eps ^ 2 - 2 * p * eps ≤ (X * eps - p) ^ 2 / X := by
      have hX_ne : X ≠ 0 := by linarith
      have hid : (X * eps - p) ^ 2 / X = X * eps ^ 2 - 2 * p * eps + p ^ 2 / X := by
        field_simp [hX_ne]
        ring
      rw [hid]
      linarith [div_nonneg (sq_nonneg p) (show (0 : ℝ) ≤ X by linarith)]
    have hlow3 : Real.log (D : ℝ) ≤ X * eps ^ 2 - 2 * p * eps := by
      have hnum : 0 ≤ (1 - p) * Real.log (D : ℝ) +
          eps * (Real.log (D : ℝ) + eps - 2) +
          2 * eps * ((1 - eps) - p * (p - eps)) := by
        have t1 : 0 ≤ (1 - p) * Real.log (D : ℝ) :=
          mul_nonneg (sub_nonneg.mpr hp_lt1.le) (by linarith)
        have t2 : 0 ≤ eps * (Real.log (D : ℝ) + eps - 2) :=
          mul_nonneg heps_pos.le (by linarith)
        have t3 : 0 ≤ 2 * eps * ((1 - eps) - p * (p - eps)) := by
          have hprod : p * (p - eps) ≤ 1 * (1 - eps) :=
            mul_le_mul hp_lt1.le (by linarith) hpme_pos.le zero_le_one
          exact mul_nonneg (by positivity) (by linarith)
        linarith
      have hid : X * eps ^ 2 - 2 * p * eps - Real.log (D : ℝ) =
          ((1 - p) * Real.log (D : ℝ) +
            eps * (Real.log (D : ℝ) + eps - 2) +
            2 * eps * ((1 - eps) - p * (p - eps))) / (p - eps) := by
        have hDe_sq : ((D : ℝ) - 1) * eps ^ 2 = Real.log (D : ℝ) - eps ^ 2 := by
          rw [heps_sq]
          field_simp [hD_pos.ne']
        dsimp only [X]
        field_simp [hpme_pos.ne']
        linear_combination hDe_sq
      have hdiv_nn : 0 ≤ X * eps ^ 2 - 2 * p * eps - Real.log (D : ℝ) := by
        rw [hid]
        exact div_nonneg hnum hpme_pos.le
      linarith
    exact hlow3.trans (hlow2.trans (hlow1.trans hmono))
  obtain ⟨C, -, hC_dist, -, hC_vol⟩ :=
    exists_code_gilbert_bound (ι := Fin N) (α := F) (d := D) (by omega)
  simp only [Fintype.card_fin] at hC_vol
  have hfloor_eq : ⌊δ * (N : ℝ)⌋₊ = D - 1 := by
    have hprod : δ * (N : ℝ) = ((D - 1 : ℕ) : ℝ) := by
      dsimp only [δ]
      rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      exact div_mul_cancel₀ _ (by positivity)
    rw [hprod, Nat.floor_natCast]
  have htail_eq : (hammingBallVolume q N (D - 1) : ℝ) / (q : ℝ) ^ N =
      binomLeTailProb N p δ := by
    rw [← hfloor_eq]
    exact (binomLeTailProb_eq_hammingBallVolume_div (by omega) hδ_pos.le hδ_lt1.le).symm
  have htail_le : binomLeTailProb N p δ ≤
      (q : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase q δ)) :=
    binomLeTailProb_le_rpow_qaryEntropyBase hq2 hN_pos hδ_pos.le hδ_lt_p.le
  have hkl := kl_quadratic_bound hp_pos hp_lt1 hδ_pos hδ_lt1
  have hent_eq := mul_one_sub_qaryEntropyBase_eq_kl hq2 hδ_pos hδ_lt1
  have hexp_le : (q : ℝ) ^ (-(N : ℝ) * (1 - Real.qaryEntropyBase q δ)) ≤ 1 / (D : ℝ) ^ 2 := by
    rw [Real.rpow_def_of_pos hq_pos]
    have harg : Real.log (q : ℝ) * (-(N : ℝ) * (1 - Real.qaryEntropyBase q δ)) ≤
        -(2 * Real.log (D : ℝ)) := by
      have h1 : Real.log (q : ℝ) * (-(N : ℝ) * (1 - Real.qaryEntropyBase q δ)) =
          -(N : ℝ) * (Real.log (q : ℝ) * (1 - Real.qaryEntropyBase q δ)) := by ring
      rw [h1, hent_eq]
      nlinarith [show (0 : ℝ) ≤ N by positivity]
    have hexp := Real.exp_le_exp.mpr harg
    rw [Real.exp_neg, show (2 : ℝ) * Real.log (D : ℝ) = Real.log ((D : ℝ) ^ 2) by
      rw [Real.log_pow]; ring, Real.exp_log (by positivity), ← one_div] at hexp
    exact hexp
  have hvol_pos : (0 : ℝ) < hammingBallVolume q N (D - 1) :=
    Nat.cast_pos.mpr (hammingBallVolume_pos q N (D - 1))
  have hD2_le_card : D ^ 2 ≤ Nat.card C := by
    have h1 : (hammingBallVolume q N (D - 1) : ℝ) / (q : ℝ) ^ N ≤ 1 / (D : ℝ) ^ 2 :=
      htail_eq.symm ▸ htail_le.trans hexp_le
    have h2 : (D : ℝ) ^ 2 * (hammingBallVolume q N (D - 1) : ℝ) ≤ (q : ℝ) ^ N := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h1
      linarith
    have h3 : (q : ℝ) ^ N ≤ (Nat.card C : ℝ) * (hammingBallVolume q N (D - 1) : ℝ) := by
      exact_mod_cast hC_vol
    have h4 : (D : ℝ) ^ 2 ≤ (Nat.card C : ℝ) :=
      le_of_mul_le_mul_right (h2.trans h3) hvol_pos
    exact_mod_cast h4
  have hM_le_card : M ≤ Nat.card C := hM.trans hD2_le_card
  classical
  have hfin_card : M ≤ C.toFinset.card := by
    simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using hM_le_card
  let emb : Fin M → C := fun i ↦
    ⟨(C.toFinset.equivFin.symm (Fin.castLE hfin_card i)).1,
      Set.mem_toFinset.mp (C.toFinset.equivFin.symm (Fin.castLE hfin_card i)).2⟩
  have hemb_inj : Function.Injective emb := fun i j hij ↦ by
    have hval : (C.toFinset.equivFin.symm (Fin.castLE hfin_card i) : Fin N → F) =
        (C.toFinset.equivFin.symm (Fin.castLE hfin_card j) : Fin N → F) :=
      congrArg (Subtype.val : C → Fin N → F) hij
    have h1 : C.toFinset.equivFin.symm (Fin.castLE hfin_card i) =
        C.toFinset.equivFin.symm (Fin.castLE hfin_card j) := Subtype.ext hval
    exact Fin.castLE_injective hfin_card (C.toFinset.equivFin.symm.injective h1)
  have hcode : IsHammingDistCode D (fun i : Fin M ↦ (emb i).1) :=
    ⟨fun i j hij ↦ hemb_inj (Subtype.ext hij),
      fun i j hij ↦ hC_dist (emb i).1 (emb i).2 (emb j).1 (emb j).2
        (fun h ↦ hij (hemb_inj (Subtype.ext h)))⟩
  exact (Nat.cast_le.mpr (minLengthHammingConst_le hcode)).trans hN_le

/-- **Corollary (`cor:locally-asymptotic`)**: let `f : (Fin k → F) → β` admit a
`(d_f - 1)`-pair-separating `lam`-colouring, `1 ≤ d_d`, `10 ≤ d_f - d_d - 1`,
`Fintype.card F < lam ≤ (d_f - d_d - 1) ^ 2`, and `C : LinearCode F (Fin n)` be a systematic
linear `[n, k]_q` code with `d_p(C) ≥ d_d + 1`. Then
`optRedundancyPair F f d_d d_f ≤ n - k + minLengthHammingConst F lam (d_f - d_d - 1)` and
`(n - k + minLengthHammingConst F lam (d_f - d_d - 1) : ℝ) ≤
  (n - k : ℝ) + q * (d_f - d_d - 2) / (q * (1 - Real.sqrt (Real.log (d_f - d_d - 1) /
    (d_f - d_d - 1))) - 1)`. -/
theorem optRedundancyPair_le_asymptotic {k n lam d_d d_f : ℕ} {F β : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hkn : k ≤ n) (hdd : 1 ≤ d_d)
    (hdiff : 10 ≤ d_f - d_d - 1) (hlam_gt : Fintype.card F < lam)
    (hlam_le : lam ≤ (d_f - d_d - 1) ^ 2)
    {f : (Fin k → F) → β} {col : (Fin k → F) → Fin lam}
    (hcol : IsPairSeparatingColouring f (d_f - 1) col)
    (C : LinearCode F (Fin n)) (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (hd : d_d + 1 ≤ bSymbolMinDist 2 (C : Set (Fin n → F))) :
    optRedundancyPair F f d_d d_f ≤ n - k + minLengthHammingConst F lam (d_f - d_d - 1) ∧
      ((n - k + minLengthHammingConst F lam (d_f - d_d - 1) : ℕ) : ℝ) ≤
        ((n - k : ℕ) : ℝ) +
          (Fintype.card F : ℝ) * ((d_f - d_d - 2 : ℕ) : ℝ) /
            ((Fintype.card F : ℝ) *
              (1 - Real.sqrt (Real.log ((d_f - d_d - 1 : ℕ) : ℝ) /
                ((d_f - d_d - 1 : ℕ) : ℝ))) - 1) := by
  have hmono_dd : optRedundancyPair F f d_d d_f ≤ optRedundancyPair F f (d_d + 1) d_f := by
    obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq f (d_d + 1) d_f
    exact optRedundancyPair_le
      ⟨henc.1, fun x y hxy ↦ Nat.le_of_succ_le (henc.2.1 x y hxy), henc.2.2⟩
  have hcol_bound := optRedundancyPair_le_of_colouring hkn (by omega : 1 ≤ d_d + 1)
    (by omega : d_d + 1 < d_f) hcol C hsys hd
  have hsucc : minLengthPairConst F lam (d_f - (d_d + 1) + 1) ≤
      minLengthHammingConst F lam (d_f - d_d - 1) := by
    have heq : d_f - (d_d + 1) + 1 = (d_f - d_d - 1) + 1 := by omega
    rw [heq]
    exact minLengthPairConst_succ_le_minLengthHammingConst hlam_gt (by omega)
  refine ⟨by omega, ?_⟩
  have hasymp := minLengthHammingConst_le_asymptotic (F := F) hdiff hlam_le
  have hsub : ((d_f - d_d - 1 : ℕ) : ℝ) - 1 = ((d_f - d_d - 2 : ℕ) : ℝ) := by
    rw [show d_f - d_d - 2 = (d_f - d_d - 1) - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ d_f - d_d - 1), Nat.cast_one]
  rw [hsub] at hasymp
  rw [Nat.cast_add]
  linarith

end AsymptoticBounds

/-! ### 4. The Symbol-Pair Weight Function -/

section SymbolPairWeightFunction

/-- For `3 ≤ k` and any field `F`, the image of the symbol-pair weight function `bSymbolWeight 2`
on `Fin k → F` is `{0} ∪ {2, 3, ..., k}`: `0` is attained by `0`, `1` is never attained, and
every `2 ≤ w ≤ k` is attained. -/
theorem image_bSymbolWeight_fin {k : ℕ} (hk : 3 ≤ k) {F : Type*} [Field F] [DecidableEq F] :
    0 ∈ Set.range (bSymbolWeight 2 (n := k) (α := F)) ∧
      1 ∉ Set.range (bSymbolWeight 2 (n := k) (α := F)) ∧
      (∀ w : ℕ, 2 ≤ w → w ≤ k → w ∈ Set.range (bSymbolWeight 2 (n := k) (α := F))) := by
  refine ⟨⟨0, bSymbolWeight_zero 2 k⟩, ?_, fun w hw2 hwk ↦ ?_⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [bSymbolWeight_zero] at hx
      omega
    have hnorm_pos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx0
    have hnorm_le : hammingNorm x ≤ bSymbolWeight 2 x := by
      rw [← hammingDist_zero_right x, ← bSymbolDist_zero_right 2 x]
      exact hammingDist_le_bSymbolDist x 0
    have hcb := hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := k)
      (by omega) (by omega) hnorm_pos (by omega)
    omega
  · let m := w - 1
    let x : Fin k → F := fun i ↦ if i.1 < m then 1 else 0
    refine ⟨x, le_antisymm ?_ ?_⟩
    · rw [bSymbolWeight_def, hammingNorm]
      have : NeZero k := ⟨by omega⟩
      have hsub : (Finset.univ.filter fun i : Fin k ↦ bSymbolRead 2 k x i ≠ 0) ⊆
          insert ⟨k - 1, by omega⟩ (Finset.univ.filter fun i : Fin k ↦ i.1 < m) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        by_cases hik : i.1 = k - 1
        · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext hik
          rw [hi_eq]
          exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
          by_contra him
          have h0 : x i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h him
          have him1 : ¬ ((i.1 + 1) % k < m) := by
            have hlt_k : i.1 + 1 < k := by omega
            rw [Nat.mod_eq_of_lt hlt_k]
            omega
          have h1 : x ⟨(i.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h him1
          apply hi.2
          ext j
          fin_cases j
          · rw [bSymbolRead_apply_val]
            simpa [Nat.mod_eq_of_lt i.2] using h0
          · rw [bSymbolRead_apply_val]
            exact h1
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.1 < m).card = m := by
        have hbij : (Finset.univ.filter fun i : Fin k ↦ i.1 < m).card =
            (Finset.univ : Finset (Fin m)).card :=
          Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h))
            (fun t _ ↦ ⟨⟨t.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)
        simpa using hbij
      omega
    · have hnorm : hammingNorm x = m := by
        rw [hammingNorm]
        have hfilt : (Finset.univ.filter fun i : Fin k ↦ x i ≠ 0) =
            Finset.univ.filter fun i : Fin k ↦ i.1 < m := by
          ext i
          simp [x]
        rw [hfilt]
        have hbij : (Finset.univ.filter fun i : Fin k ↦ i.1 < m).card =
            (Finset.univ : Finset (Fin m)).card :=
          Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h))
            (fun t _ ↦ ⟨⟨t.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)
        simpa using hbij
      have hcb := hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := k)
        (by omega) (by omega) (by rw [hnorm]; omega) (by rw [hnorm]; omega)
      omega

/-- **Lemma (`lem:pair-weight-fcc`)**: for the symbol-pair weight function `f(x) = w_p(x)`, odd
distances `d_d = 2 * t_d + 1` and `d_f = 2 * t_f + 1` satisfying `t_d ≤ t_f`, and a systematic
linear `[n, k]_q` code `C` with `d_p(C) ≥ d_d`,
`optRedundancyPair F (bSymbolWeight 2) (2 * t_d + 1) (2 * t_f + 1) ≤
  n - k + minLengthPairConst F (2 * t_f + 1) ((2 * t_f + 1) - (2 * t_d + 1) + 1)`.
(Generalizes the source assumption `3 ≤ k` to all `k : ℕ`.) -/
theorem optRedundancyPair_bSymbolWeight_le {k n t_d t_f : ℕ} {F : Type*}
    [Field F] [DecidableEq F] (hkn : k ≤ n) (ht : t_d ≤ t_f)
    (C : LinearCode F (Fin n)) (hsys : IsInformationSet C {i : Fin n | i.1 < k})
    (hd : 2 * t_d + 1 ≤ bSymbolMinDist 2 (C : Set (Fin n → F))) :
    optRedundancyPair F (bSymbolWeight 2 (n := k) (α := F)) (2 * t_d + 1) (2 * t_f + 1) ≤
      n - k + minLengthPairConst F (2 * t_f + 1) ((2 * t_f + 1) - (2 * t_d + 1) + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · let c := systematicEncoder hkn hsys
    have henc : IsFCSPCDP (bSymbolWeight 2 (n := k) (α := F)) (2 * t_d + 1) (2 * t_d + 1) c := by
      refine ⟨isSystematicEncoding_systematicEncoder hkn hsys, ?_, ?_⟩
      · intro x y hxy
        exact hd.trans (minPairDist_le_bSymbolDist_systematicEncoder hkn hsys hxy)
      · intro x y hfxy
        exact hd.trans (minPairDist_le_bSymbolDist_systematicEncoder hkn hsys
          (fun h ↦ hfxy (congrArg _ h)))
    exact (optRedundancyPair_le henc).trans (Nat.le_add_right _ _)
  · let d_d := 2 * t_d + 1
    let d_f := 2 * t_f + 1
    let col : (Fin k → F) → Fin d_f := fun x ↦
      ⟨bSymbolWeight 2 x % d_f, Nat.mod_lt _ (by omega)⟩
    have hcol : IsPairSeparatingColouring (bSymbolWeight 2 (n := k) (α := F)) (d_f - 1) col := by
      intro x y hxy hfne heq
      have hmod : bSymbolWeight 2 x % d_f = bSymbolWeight 2 y % d_f := congrArg Fin.val heq
      have htri₁ : bSymbolWeight 2 y ≤ bSymbolWeight 2 x + bSymbolDist 2 x y := by
        simpa [bSymbolDist_zero_left] using bSymbolDist_triangle 2 (0 : Fin k → F) x y
      have htri₂ : bSymbolWeight 2 x ≤ bSymbolWeight 2 y + bSymbolDist 2 x y := by
        simpa [bSymbolDist_zero_left, bSymbolDist_comm] using
          bSymbolDist_triangle 2 (0 : Fin k → F) y x
      rcases lt_or_gt_of_ne hfne with hlt | hgt
      · exact mod_ne_of_lt_of_sub_lt hlt (by omega) hmod
      · exact mod_ne_of_lt_of_sub_lt hgt (by omega) hmod.symm
    exact optRedundancyPair_le_of_colouring hkn (by omega : 1 ≤ d_d) (by omega : d_d < d_f)
      hcol C hsys hd

end SymbolPairWeightFunction

end Papers.arxiv_2609_10989
