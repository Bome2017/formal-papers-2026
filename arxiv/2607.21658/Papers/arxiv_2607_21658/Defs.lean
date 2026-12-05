module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import PaperLib.GroupTheory.Growth.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval

/-!
# Directional Growth Definitions and Lamplighter Group Setup

Defines the directional fiber counts, sphere-fiber counts, and directional growth spectrum for a
finitely generated group equipped with a surjective homomorphism to `ℤ`,
together with the lamplighter group `L_F = F ≀ ℤ` realized canonically as
`StandardRestrictedWreathProduct F (Multiplicative ℤ)`, its standard symmetric generating set,
cursor homomorphism, base subgroup, lamp support, hull length, hull extensions, and cursor-reversing
automorphism.

## Main declarations

* `Papers.arxiv_2607_21658.fiberFinset`, `Papers.arxiv_2607_21658.fiberCount`,
  `Papers.arxiv_2607_21658.sphereFiberFinset`, `Papers.arxiv_2607_21658.sphereFiberCount`,
  `Papers.arxiv_2607_21658.HasDirectionalGrowthSpectrum`.
* `Papers.arxiv_2607_21658.abs_toAdd_le_wordLength`,
  `Papers.arxiv_2607_21658.fiberCount_eq_zero_of_lt_abs`,
  `Papers.arxiv_2607_21658.sum_fiberCount_eq_wordGrowth`.
* `Papers.arxiv_2607_21658.Lamplighter`, `Papers.arxiv_2607_21658.cursorShift`,
  `Papers.arxiv_2607_21658.lampGen`, `Papers.arxiv_2607_21658.stdGenFinset`,
  `Papers.arxiv_2607_21658.cursorHom`, `Papers.arxiv_2607_21658.cursor`,
  `Papers.arxiv_2607_21658.baseSubgroup`, `Papers.arxiv_2607_21658.lampSupport`,
  `Papers.arxiv_2607_21658.lampCount`, `Papers.arxiv_2607_21658.hullFinset`,
  `Papers.arxiv_2607_21658.hullLeft`, `Papers.arxiv_2607_21658.hullRight`,
  `Papers.arxiv_2607_21658.hullLength`, `Papers.arxiv_2607_21658.leftExt`,
  `Papers.arxiv_2607_21658.rightExt`, `Papers.arxiv_2607_21658.flipAut`.
* `Papers.arxiv_2607_21658.isSymmetricGeneratingSet_stdGenFinset`,
  `Papers.arxiv_2607_21658.surjective_cursorHom`,
  `Papers.arxiv_2607_21658.wordLength_flipAut`,
  `Papers.arxiv_2607_21658.fiberCount_neg_lamplighter`.

## Source correspondence

Corresponds to Section 1 (`\label{def:spectrum}`, lines 50–61) and Section 2 (lines 174–191) of
`arXiv:2607.21658v1`.

## Formalization Notes

None for the definitions in this module.
-/

public section

open Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2607_21658

/-! ### 1. General Directional Growth Setup -/

section GeneralSetup

variable {G : Type*} [Group G]

/-- The finite set of elements in the closed word ball `Group.wordBall S n` lying in the fiber
`π x = Multiplicative.ofAdd j`. -/
def fiberFinset [DecidableEq G] (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) (n : ℕ) :
    Finset G :=
  (Group.wordBall S n).filter fun x ↦ Multiplicative.toAdd (π x) = j

/-- Definitional unfolding of `fiberFinset`. -/
theorem fiberFinset_def [DecidableEq G] (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ)
    (n : ℕ) :
    fiberFinset S π j n =
      (Group.wordBall S n).filter fun x ↦ Multiplicative.toAdd (π x) = j := by rfl

/-- Membership characterization for `fiberFinset`. -/
@[simp, grind =]
theorem mem_fiberFinset_iff [DecidableEq G] {S : Finset G} {π : G →* Multiplicative ℤ} {j : ℤ}
    {n : ℕ} {x : G} :
    x ∈ fiberFinset S π j n ↔
      x ∈ Subgroup.closure (S : Set G) ∧
        Group.wordLength (S : Set G) x ≤ n ∧ Multiplicative.toAdd (π x) = j := by
  simp [fiberFinset_def, Group.mem_wordBall_iff, and_assoc]

/-- The fiber count `N_j(n) = #{x ∈ ⟨S⟩ : |x|_S ≤ n, π(x) = j}`, defined without `[DecidableEq G]`.
-/
noncomputable def fiberCount (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) (n : ℕ) : ℕ := by
  classical exact (fiberFinset S π j n).card

/-- Definitional characterization of `fiberCount` via `fiberFinset.card`. -/
@[simp, grind =]
theorem card_fiberFinset [DecidableEq G] (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ)
    (n : ℕ) :
    (fiberFinset S π j n).card = fiberCount S π j n := by
  unfold fiberCount
  congr 1
  ext x
  simp [mem_fiberFinset_iff]

/-- The finite set of elements on the word sphere `Group.wordSphereFinset S n` lying in the fiber
`π x = Multiplicative.ofAdd j`. -/
noncomputable def sphereFiberFinset [DecidableEq G] (S : Finset G) (π : G →* Multiplicative ℤ)
    (j : ℤ) (n : ℕ) : Finset G :=
  (Group.wordSphereFinset S n).filter fun x ↦ Multiplicative.toAdd (π x) = j

/-- Definitional unfolding of `sphereFiberFinset`. -/
theorem sphereFiberFinset_def [DecidableEq G] (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ)
    (n : ℕ) :
    sphereFiberFinset S π j n =
      (Group.wordSphereFinset S n).filter fun x ↦ Multiplicative.toAdd (π x) = j := by rfl

/-- Membership characterization for `sphereFiberFinset`. -/
@[simp, grind =]
theorem mem_sphereFiberFinset_iff [DecidableEq G] {S : Finset G} {π : G →* Multiplicative ℤ}
    {j : ℤ} {n : ℕ} {x : G} :
    x ∈ sphereFiberFinset S π j n ↔
      x ∈ Subgroup.closure (S : Set G) ∧
        Group.wordLength (S : Set G) x = n ∧ Multiplicative.toAdd (π x) = j := by
  simp [sphereFiberFinset_def, Group.mem_wordSphereFinset_iff, and_assoc]

/-- The sphere-fiber count `#{x ∈ ⟨S⟩ : |x|_S = n, π(x) = j}`. -/
noncomputable def sphereFiberCount (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) (n : ℕ) :
    ℕ := by
  classical exact (sphereFiberFinset S π j n).card

/-- Cardinality of `sphereFiberFinset` equals `sphereFiberCount`. -/
@[simp, grind =]
theorem card_sphereFiberFinset [DecidableEq G] (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ)
    (n : ℕ) :
    (sphereFiberFinset S π j n).card = sphereFiberCount S π j n := by
  unfold sphereFiberCount
  congr 1
  ext x
  simp [mem_sphereFiberFinset_iff]

/-- Ball fiber counts are monotone in the radius `n`. -/
theorem fiberCount_mono (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) {m n : ℕ}
    (hmn : m ≤ n) :
    fiberCount S π j m ≤ fiberCount S π j n := by
  classical
  rw [← card_fiberFinset, ← card_fiberFinset]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [mem_fiberFinset_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1.trans hmn, hx.2.2⟩

/-- Sphere-fiber counts partition ball-fiber counts by radius:
`N_j(n + 1) = N_j(n) + S_j(n + 1)`. -/
theorem fiberCount_succ (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) (n : ℕ) :
    fiberCount S π j (n + 1) = fiberCount S π j n + sphereFiberCount S π j (n + 1) := by
  classical
  rw [← card_fiberFinset, ← card_fiberFinset, ← card_sphereFiberFinset]
  have hdisj : Disjoint (fiberFinset S π j n) (sphereFiberFinset S π j (n + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_fiberFinset_iff] at hx1
    rw [mem_sphereFiberFinset_iff] at hx2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, mem_fiberFinset_iff, mem_sphereFiberFinset_iff]
  constructor
  · rintro ⟨hcl, hle, hπ⟩
    rcases Nat.le_succ_iff.mp hle with h | h
    · exact Or.inl ⟨hcl, h, hπ⟩
    · exact Or.inr ⟨hcl, h, hπ⟩
  · rintro (⟨hcl, hle, hπ⟩ | ⟨hcl, heq, hπ⟩)
    · exact ⟨hcl, Nat.le_succ_of_le hle, hπ⟩
    · exact ⟨hcl, heq.le, hπ⟩

/-- For `n ≥ 1`, the sphere-fiber count equals `N_j(n) - N_j(n - 1)`. -/
theorem sphereFiberCount_succ_eq_sub (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) (n : ℕ) :
    sphereFiberCount S π j (n + 1) = fiberCount S π j (n + 1) - fiberCount S π j n := by
  rw [fiberCount_succ, Nat.add_sub_cancel_left]

/-- Every sphere fiber is contained in the corresponding ball fiber. -/
theorem sphereFiberCount_le_fiberCount (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) (n : ℕ) :
    sphereFiberCount S π j n ≤ fiberCount S π j n := by
  classical
  rw [← card_sphereFiberFinset, ← card_fiberFinset]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [mem_sphereFiberFinset_iff] at hx
  rw [mem_fiberFinset_iff]
  exact ⟨hx.1, hx.2.1.le, hx.2.2⟩

/-- At radius `0`, the ball fiber count is `1` for `j = 0` and `0` otherwise. -/
@[simp]
theorem fiberCount_zero (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) :
    fiberCount S π j 0 = if j = 0 then 1 else 0 := by
  classical
  rw [← card_fiberFinset, fiberFinset_def, Group.wordBall_zero, Finset.filter_singleton]
  split_ifs with h <;> simp_all

/-- At radius `0`, the sphere fiber count is `1` for `j = 0` and `0` otherwise. -/
@[simp]
theorem sphereFiberCount_zero (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ) :
    sphereFiberCount S π j 0 = if j = 0 then 1 else 0 := by
  classical
  rw [← card_sphereFiberFinset, sphereFiberFinset_def, Group.wordSphereFinset_zero,
    Finset.filter_singleton]
  split_ifs with h <;> simp_all

/-- Ball fiber count equals the sum of sphere fiber counts up to radius `n`. -/
theorem fiberCount_eq_sum_sphereFiberCount (S : Finset G) (π : G →* Multiplicative ℤ) (j : ℤ)
    (n : ℕ) :
    fiberCount S π j n = ∑ k ∈ Finset.range (n + 1), sphereFiberCount S π j k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, fiberCount_succ]

/-- The directional growth spectrum predicate: for every `β ∈ [-1, 1]`,
`(1 / n) * log N_{⌊β n⌋}(n) → I β` as `n → ∞`. -/
def HasDirectionalGrowthSpectrum (S : Finset G) (π : G →* Multiplicative ℤ) (I : ℝ → ℝ) : Prop :=
  ∀ β ∈ Set.Icc (-1 : ℝ) 1,
    Tendsto (fun n : ℕ ↦ Real.log (fiberCount S π ⌊β * (n : ℝ)⌋ n : ℝ) / (n : ℝ))
      atTop (𝓝 (I β))

/-- Definitional unfolding of `HasDirectionalGrowthSpectrum`. -/
theorem hasDirectionalGrowthSpectrum_def (S : Finset G) (π : G →* Multiplicative ℤ) (I : ℝ → ℝ) :
    HasDirectionalGrowthSpectrum S π I =
      ∀ β ∈ Set.Icc (-1 : ℝ) 1,
        Tendsto (fun n : ℕ ↦ Real.log (fiberCount S π ⌊β * (n : ℝ)⌋ n : ℝ) / (n : ℝ))
          atTop (𝓝 (I β)) := by rfl

/-- If `π` maps every generator in `S` into `{-1, 0, 1}`, then `|π(x)| ≤ |x|_S` for all
`x ∈ ⟨S⟩` (1-Lipschitzness of `π`). -/
theorem abs_toAdd_le_wordLength {S : Set G} {π : G →* Multiplicative ℤ}
    (hπ : ∀ s ∈ S, |Multiplicative.toAdd (π s)| ≤ 1) {x : G} (hx : x ∈ Subgroup.closure S) :
    |Multiplicative.toAdd (π x)| ≤ (Group.wordLength S x : ℤ) := by
  have hmem : x ∈ Group.symmUnit S ^ Group.wordLength S x :=
    Group.mem_symmUnit_pow_wordLength_of_mem_closure hx
  have hstep : ∀ g ∈ Group.symmUnit S, |Multiplicative.toAdd (π g)| ≤ 1 := by
    intro g hg
    rcases Group.mem_symmUnit_iff.mp hg with hs | hinv | rfl
    · exact hπ g hs
    · simpa [map_inv] using hπ g⁻¹ hinv
    · simp
  have hpow : ∀ (k : ℕ) {y : G}, y ∈ Group.symmUnit S ^ k →
      |Multiplicative.toAdd (π y)| ≤ (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [pow_zero, Set.mem_one] at hy
      subst hy
      simp
    | succ k ih =>
      intro y hy
      rw [pow_succ, Set.mem_mul] at hy
      rcases hy with ⟨u, hu, v, hv, rfl⟩
      have hu' := ih hu
      have hv' := hstep v hv
      calc
        |Multiplicative.toAdd (π (u * v))|
            = |Multiplicative.toAdd (π u) + Multiplicative.toAdd (π v)| := by
                simp [map_mul]
        _ ≤ |Multiplicative.toAdd (π u)| + |Multiplicative.toAdd (π v)| := abs_add_le _ _
        _ ≤ (k : ℤ) + 1 := add_le_add hu' hv'
        _ = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  exact hpow _ hmem

/-- Under the 1-Lipschitz hypothesis `π(S) ⊆ {-1, 0, 1}`, fibers with `|j| > n` are empty. -/
theorem fiberCount_eq_zero_of_lt_abs {S : Finset G} {π : G →* Multiplicative ℤ}
    (hπ : ∀ s ∈ S, |Multiplicative.toAdd (π s)| ≤ 1) {j : ℤ} {n : ℕ} (hj : (n : ℤ) < |j|) :
    fiberCount S π j n = 0 := by
  classical
  rw [← card_fiberFinset, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_fiberFinset_iff] at hx
  have hle := abs_toAdd_le_wordLength (S := (S : Set G)) (fun s hs ↦ hπ s hs) hx.1
  rw [hx.2.2] at hle
  have hle' : |j| ≤ (n : ℤ) := hle.trans (Int.ofNat_le.mpr hx.2.1)
  omega

/-- Under `π(S) ⊆ {-1, 0, 1}`, summing the fiber counts over `j ∈ [-n, n]` recovers the word-ball
volume `V(n) = Group.wordGrowth S n`. -/
theorem sum_fiberCount_eq_wordGrowth {S : Finset G} {π : G →* Multiplicative ℤ}
    (hπ : ∀ s ∈ S, |Multiplicative.toAdd (π s)| ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), fiberCount S π j n = Group.wordGrowth S n := by
  classical
  rw [← Group.card_wordBall]
  simp_rw [← card_fiberFinset, fiberFinset_def]
  rw [← Finset.card_eq_sum_card_fiberwise]
  intro x hx
  rw [Finset.mem_coe, Group.mem_wordBall_iff] at hx
  have hle := abs_toAdd_le_wordLength (S := (S : Set G)) (fun s hs ↦ hπ s hs) hx.1
  have hle' : |Multiplicative.toAdd (π x)| ≤ (n : ℤ) := hle.trans (Int.ofNat_le.mpr hx.2)
  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp hle'))

/-- Under `π(S) ⊆ {-1, 0, 1}`, summing the sphere fiber counts over `j ∈ [-n, n]` recovers the
spherical growth `Group.sphericalGrowth S n`. -/
theorem sum_sphereFiberCount_eq_sphericalGrowth {S : Finset G} {π : G →* Multiplicative ℤ}
    (hπ : ∀ s ∈ S, |Multiplicative.toAdd (π s)| ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), sphereFiberCount S π j n =
      Group.sphericalGrowth S n := by
  classical
  rw [← Group.card_wordSphereFinset]
  simp_rw [← card_sphereFiberFinset, sphereFiberFinset_def]
  rw [← Finset.card_eq_sum_card_fiberwise]
  intro x hx
  rw [Finset.mem_coe, Group.mem_wordSphereFinset_iff] at hx
  have hle := abs_toAdd_le_wordLength (S := (S : Set G)) (fun s hs ↦ hπ s hs) hx.1
  have hle' : |Multiplicative.toAdd (π x)| ≤ (n : ℤ) := by
    rw [hx.2] at hle
    exact hle
  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp hle'))

end GeneralSetup

/-! ### 2. The Lamplighter Group `L_F = F ≀ ℤ` and Standard Generators -/

section LamplighterSetup

/-- The lamplighter group `L_F = F ≀ ℤ`, realized canonically as the standard restricted wreath
product `StandardRestrictedWreathProduct F (Multiplicative ℤ)`. -/
abbrev Lamplighter (F : Type*) [Group F] :=
  StandardRestrictedWreathProduct F (Multiplicative ℤ)

variable {F : Type*} [Group F]

/-- The cursor-shift generator `t = (0, 1) ∈ L_F`. -/
def cursorShift : Lamplighter F :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

/-- Definitional unfolding of `cursorShift`. -/
theorem cursorShift_def :
    (cursorShift : Lamplighter F) = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
  rfl

/-- The base component of `cursorShift` is trivial. -/
@[simp, grind =]
theorem cursorShift_left : (cursorShift (F := F)).left = 1 := by rfl

/-- The cursor component of `cursorShift` is `ofAdd 1`. -/
@[simp, grind =]
theorem cursorShift_right : (cursorShift (F := F)).right = Multiplicative.ofAdd (1 : ℤ) := by rfl

/-- The inverse of `cursorShift` is `inr (ofAdd (-1))`. -/
@[simp]
theorem cursorShift_inv :
    (cursorShift (F := F))⁻¹ = SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ)) := by
  rw [cursorShift_def, ← map_inv]
  rfl

/-- Powers of `cursorShift` shift the cursor by `k : ℤ`. -/
@[simp]
theorem cursorShift_zpow (k : ℤ) :
    (cursorShift (F := F)) ^ k = SemidirectProduct.inr (Multiplicative.ofAdd k) := by
  rw [cursorShift_def, ← map_zpow]
  congr 1
  rw [← ofAdd_zsmul]
  simp

/-- The lamp generator at the origin `δ_0^c = single 1 c ∈ L_F`. -/
noncomputable def lampGen (c : F) : Lamplighter F :=
  RestrictedWreathProduct.single (1 : Multiplicative ℤ) c

/-- Definitional unfolding of `lampGen`. -/
theorem lampGen_def (c : F) :
    lampGen c = RestrictedWreathProduct.single (Γ := Multiplicative ℤ) (1 : Multiplicative ℤ) c :=
  by rfl

/-- `lampGen 1 = 1`. -/
@[simp]
theorem lampGen_one : lampGen (1 : F) = 1 := by
  rw [lampGen_def, map_one]

/-- `lampGen` is multiplicative. -/
@[simp]
theorem lampGen_mul (a b : F) : lampGen (a * b) = lampGen a * lampGen b := by
  rw [lampGen_def, lampGen_def, lampGen_def, map_mul]

/-- `lampGen` preserves inverses. -/
@[simp]
theorem lampGen_inv (c : F) : (lampGen c)⁻¹ = lampGen c⁻¹ := by
  rw [lampGen_def, lampGen_def, map_inv]

/-- `lampGen` is injective. -/
theorem lampGen_injective : Function.Injective (lampGen (F := F)) :=
  RestrictedWreathProduct.single_injective _

/-- Base component of `lampGen c`. -/
@[simp, grind =]
theorem lampGen_left (c : F) :
    (lampGen c).left = RestrictedBase.single (1 : Multiplicative ℤ) c := by
  rw [lampGen_def, RestrictedWreathProduct.left_single]

/-- Cursor component of `lampGen c` is trivial. -/
@[simp, grind =]
theorem lampGen_right (c : F) : (lampGen c).right = 1 := by
  rw [lampGen_def, RestrictedWreathProduct.right_single]

/-- Conjugating `lampGen c` by `t^k` places the lamp `c` at site `k`. -/
theorem cursorShift_zpow_conj_lampGen (k : ℤ) (c : F) :
    cursorShift ^ k * lampGen c * (cursorShift ^ k)⁻¹ =
      RestrictedWreathProduct.single (Multiplicative.ofAdd k) c := by
  rw [cursorShift_zpow, lampGen_def, RestrictedWreathProduct.inr_conj_single]
  simp

/-- The cursor projection homomorphism `π : L_F →* Multiplicative ℤ`. -/
def cursorHom : Lamplighter F →* Multiplicative ℤ :=
  SemidirectProduct.rightHom

/-- Definitional unfolding of `cursorHom`. -/
theorem cursorHom_def :
    (cursorHom (F := F)) = SemidirectProduct.rightHom := by rfl

/-- Evaluation of `cursorHom`. -/
@[simp, grind =]
theorem cursorHom_apply (x : Lamplighter F) : cursorHom x = x.right := by rfl

/-- `cursorHom` is surjective. -/
theorem surjective_cursorHom : Function.Surjective (cursorHom (F := F)) :=
  fun j ↦ ⟨SemidirectProduct.inr j, rfl⟩

/-- The integer cursor coordinate `j = π(x) ∈ ℤ` of `x ∈ L_F`. -/
def cursor (x : Lamplighter F) : ℤ :=
  Multiplicative.toAdd x.right

/-- Definitional unfolding of `cursor`. -/
theorem cursor_def (x : Lamplighter F) : cursor x = Multiplicative.toAdd x.right := by rfl

/-- `cursor` agrees with `Multiplicative.toAdd ∘ cursorHom`. -/
theorem toAdd_cursorHom (x : Lamplighter F) : Multiplicative.toAdd (cursorHom x) = cursor x := by
  rfl

/-- `cursor 1 = 0`. -/
@[simp]
theorem cursor_one : cursor (1 : Lamplighter F) = 0 := by rfl

/-- `cursor` is additive under group multiplication. -/
@[simp, grind =]
theorem cursor_mul (x y : Lamplighter F) : cursor (x * y) = cursor x + cursor y := by
  simp [cursor_def, SemidirectProduct.mul_right]

/-- `cursor` negates under inversion. -/
@[simp]
theorem cursor_inv (x : Lamplighter F) : cursor x⁻¹ = -cursor x := by
  simp [cursor_def, SemidirectProduct.inv_right]

/-- `cursor cursorShift = 1`. -/
@[simp]
theorem cursor_cursorShift : cursor (cursorShift (F := F)) = 1 := by rfl

/-- `cursor (lampGen c) = 0`. -/
@[simp]
theorem cursor_lampGen (c : F) : cursor (lampGen c) = 0 := by
  rw [cursor_def, lampGen_right]
  rfl

end LamplighterSetup

section LamplighterBaseAndGen

/-- The base subgroup `B_F = ker π = ⨁_ℤ F ≤ L_F`. -/
def baseSubgroup (F : Type*) [Group F] : Subgroup (Lamplighter F) :=
  (cursorHom (F := F)).ker

/-- Definitional unfolding of `baseSubgroup`. -/
theorem baseSubgroup_def (F : Type*) [Group F] :
    baseSubgroup F = (cursorHom (F := F)).ker := by rfl

/-- Membership in `baseSubgroup F` is equivalent to `cursor x = 0`. -/
@[simp, grind =]
theorem mem_baseSubgroup_iff {F : Type*} [Group F] {x : Lamplighter F} :
    x ∈ baseSubgroup F ↔ cursor x = 0 := by
  simp [baseSubgroup_def, cursor_def, MonoidHom.mem_ker, cursorHom_apply]

/-- `baseSubgroup F` is a normal subgroup of `L_F`. -/
instance instNormalBaseSubgroup {F : Type*} [Group F] : (baseSubgroup F).Normal := by
  rw [baseSubgroup_def]
  infer_instance

/-- The quotient `L_F ⧸ B_F` is canonically isomorphic to `Multiplicative ℤ`. -/
noncomputable def quotientBaseSubgroupEquiv {F : Type*} [Group F] :
    Lamplighter F ⧸ baseSubgroup F ≃* Multiplicative ℤ :=
  QuotientGroup.quotientKerEquivOfSurjective (cursorHom (F := F)) surjective_cursorHom

/-- The standard generating set `S_F = {t, t⁻¹} ∪ {δ_0^c : c ∈ F \ {1}}` of `L_F`. -/
noncomputable def stdGenFinset (F : Type*) [Group F] [Fintype F] : Finset (Lamplighter F) := by
  classical
  exact {cursorShift, cursorShift⁻¹} ∪
    (Finset.univ.filter fun c : F ↦ c ≠ 1).image lampGen

end LamplighterBaseAndGen

section LamplighterSetupContinued

variable {F : Type*} [Group F]

/-- Membership characterization for `stdGenFinset F`. -/
@[simp, grind =]
theorem mem_stdGenFinset_iff [Fintype F] {x : Lamplighter F} :
    x ∈ stdGenFinset F ↔
      x = cursorShift ∨ x = cursorShift⁻¹ ∨ ∃ c : F, c ≠ 1 ∧ lampGen c = x := by
  classical
  simp [stdGenFinset]

/-- `cursorShift` belongs to `stdGenFinset F`. -/
theorem cursorShift_mem_stdGenFinset [Fintype F] : cursorShift ∈ stdGenFinset F :=
  mem_stdGenFinset_iff.mpr (Or.inl rfl)

/-- `cursorShift⁻¹` belongs to `stdGenFinset F`. -/
theorem cursorShift_inv_mem_stdGenFinset [Fintype F] : cursorShift⁻¹ ∈ stdGenFinset F :=
  mem_stdGenFinset_iff.mpr (Or.inr (Or.inl rfl))

/-- For `c ≠ 1`, `lampGen c` belongs to `stdGenFinset F`. -/
theorem lampGen_mem_stdGenFinset [Fintype F] {c : F} (hc : c ≠ 1) :
    lampGen c ∈ stdGenFinset F :=
  mem_stdGenFinset_iff.mpr (Or.inr (Or.inr ⟨c, hc, rfl⟩))

/-- `1` does not belong to `stdGenFinset F`. -/
theorem one_notMem_stdGenFinset [Fintype F] : (1 : Lamplighter F) ∉ stdGenFinset F := by
  rw [mem_stdGenFinset_iff]
  rintro (h | h | ⟨c, hc, h⟩)
  · have := congrArg cursor h
    simp at this
  · have := congrArg cursor h
    rw [cursor_one, cursor_inv, cursor_cursorShift] at this
    omega
  · exact hc (lampGen_injective (h.trans lampGen_one.symm))

/-- Every generator in `stdGenFinset F` changes the cursor by at most `1`. -/
theorem abs_cursor_le_one_of_mem_stdGenFinset [Fintype F] {s : Lamplighter F}
    (hs : s ∈ stdGenFinset F) :
    |cursor s| ≤ 1 := by
  rcases mem_stdGenFinset_iff.mp hs with rfl | rfl | ⟨c, _, rfl⟩
  · simp
  · rw [cursor_inv, cursor_cursorShift]; norm_num
  · simp

/-- `stdGenFinset F` is closed under inversion. -/
theorem inv_stdGenFinset [Fintype F] :
    ((stdGenFinset F : Finset (Lamplighter F)) : Set (Lamplighter F))⁻¹ =
      (stdGenFinset F : Set (Lamplighter F)) := by
  ext x
  simp only [Set.mem_inv, Finset.mem_coe, mem_stdGenFinset_iff]
  constructor
  · rintro (h | h | ⟨c, hc, h⟩)
    · right; left; exact inv_eq_iff_eq_inv.mp h
    · left
      have h' : x = cursorShift⁻¹⁻¹ := inv_eq_iff_eq_inv.mp h
      rwa [inv_inv] at h'
    · right; right
      refine ⟨c⁻¹, inv_ne_one.mpr hc, ?_⟩
      rw [← lampGen_inv, h, inv_inv]
  · rintro (rfl | rfl | ⟨c, hc, rfl⟩)
    · right; left; rfl
    · left; exact inv_inv _
    · right; right
      exact ⟨c⁻¹, inv_ne_one.mpr hc, (lampGen_inv c).symm⟩

/-- `stdGenFinset F` generates `L_F`. -/
theorem closure_stdGenFinset_eq_top [Fintype F] :
    Subgroup.closure (stdGenFinset F : Set (Lamplighter F)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ht : cursorShift ∈ Subgroup.closure (stdGenFinset F : Set (Lamplighter F)) :=
    Subgroup.subset_closure cursorShift_mem_stdGenFinset
  have hsingle : ∀ (i : Multiplicative ℤ) (c : F),
      SemidirectProduct.inl (RestrictedBase.single i c) ∈
        Subgroup.closure (stdGenFinset F : Set (Lamplighter F)) := by
    intro i c
    have heq : SemidirectProduct.inl (RestrictedBase.single i c) =
        RestrictedWreathProduct.single (Γ := Multiplicative ℤ) i c := by
      rw [RestrictedWreathProduct.single_def, MonoidHom.comp_apply]
    rw [heq]
    by_cases hc : c = 1
    · subst hc; simp
    · have hc' : lampGen c ∈ Subgroup.closure (stdGenFinset F : Set (Lamplighter F)) :=
        Subgroup.subset_closure (lampGen_mem_stdGenFinset hc)
      have hconj := cursorShift_zpow_conj_lampGen (Multiplicative.toAdd i) c
      rw [ofAdd_toAdd] at hconj
      rw [← hconj]
      exact mul_mem (mul_mem (zpow_mem ht _) hc') (inv_mem (zpow_mem ht _))
  have hinl : SemidirectProduct.inl x.left ∈
      Subgroup.closure (stdGenFinset F : Set (Lamplighter F)) := by
    rw [← RestrictedBase.noncommProd_support_single x.left]
    rw [Finset.map_noncommProd]
    refine Finset.noncommProd_induction _ _ _ _ (fun _ _ ↦ mul_mem) (one_mem _) fun i _ ↦ ?_
    exact hsingle i _
  have hinr : SemidirectProduct.inr x.right ∈
      Subgroup.closure (stdGenFinset F : Set (Lamplighter F)) := by
    have hpow := cursorShift_zpow (F := F) (Multiplicative.toAdd x.right)
    rw [ofAdd_toAdd] at hpow
    rw [← hpow]
    exact zpow_mem ht _
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact mul_mem hinl hinr

/-- `stdGenFinset F` is a symmetric generating set of `L_F`. -/
theorem isSymmetricGeneratingSet_stdGenFinset [Fintype F] :
    Group.IsSymmetricGeneratingSet (stdGenFinset F : Set (Lamplighter F)) :=
  Group.isSymmetricGeneratingSet_iff.mpr ⟨inv_stdGenFinset, closure_stdGenFinset_eq_top⟩

/-! ### 3. Lamp Support, Hull, and Extensions -/

/-- The finite set of integer sites `i ∈ ℤ` where the lamp configuration of `x ∈ L_F` is
nontrivial (`η(i) ≠ 1`). -/
noncomputable def lampSupport (x : Lamplighter F) : Finset ℤ :=
  x.left.support.map ⟨Multiplicative.toAdd, Multiplicative.toAdd.injective⟩

/-- Definitional unfolding of `lampSupport`. -/
theorem lampSupport_def (x : Lamplighter F) :
    lampSupport x = x.left.support.map ⟨Multiplicative.toAdd, Multiplicative.toAdd.injective⟩ := by
  rfl

/-- Membership characterization for `lampSupport x`. -/
@[simp, grind =]
theorem mem_lampSupport_iff {x : Lamplighter F} {i : ℤ} :
    i ∈ lampSupport x ↔ (x.left : Multiplicative ℤ → F) (Multiplicative.ofAdd i) ≠ 1 := by
  simp only [lampSupport_def, Finset.mem_map, Function.Embedding.coeFn_mk,
    RestrictedBase.mem_support_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hi
    exact ⟨Multiplicative.ofAdd i, hi, by simp⟩

/-- The lamp count `m(x) = |supp η|` of `x ∈ L_F`. -/
noncomputable def lampCount (x : Lamplighter F) : ℕ :=
  (lampSupport x).card

/-- Definitional unfolding of `lampCount`. -/
theorem lampCount_def (x : Lamplighter F) : lampCount x = (lampSupport x).card := by rfl

/-- `lampCount 1 = 0`. -/
@[simp]
theorem lampCount_one : lampCount (1 : Lamplighter F) = 0 := by
  simp [lampCount_def, lampSupport_def]

/-- The finite set `supp η ∪ {0, cursor x} ⊆ ℤ` spanning the convex hull of `x`. -/
noncomputable def hullFinset (x : Lamplighter F) : Finset ℤ :=
  insert 0 (insert (cursor x) (lampSupport x))

/-- Definitional unfolding of `hullFinset`. -/
theorem hullFinset_def (x : Lamplighter F) :
    hullFinset x = insert 0 (insert (cursor x) (lampSupport x)) := by rfl

/-- `0` belongs to `hullFinset x`. -/
theorem zero_mem_hullFinset (x : Lamplighter F) : (0 : ℤ) ∈ hullFinset x := by
  simp [hullFinset_def]

/-- `cursor x` belongs to `hullFinset x`. -/
theorem cursor_mem_hullFinset (x : Lamplighter F) : cursor x ∈ hullFinset x := by
  simp [hullFinset_def]

/-- `lampSupport x ⊆ hullFinset x`. -/
theorem lampSupport_subset_hullFinset (x : Lamplighter F) : lampSupport x ⊆ hullFinset x := by
  intro i hi
  simp [hullFinset_def, hi]

/-- `hullFinset x` is always nonempty. -/
theorem hullFinset_nonempty (x : Lamplighter F) : (hullFinset x).Nonempty :=
  ⟨0, zero_mem_hullFinset x⟩

/-- The left endpoint `a(x) = min(supp η ∪ {0, j})` of the hull of `x`. -/
noncomputable def hullLeft (x : Lamplighter F) : ℤ :=
  (hullFinset x).min' (hullFinset_nonempty x)

/-- The right endpoint `b(x) = max(supp η ∪ {0, j})` of the hull of `x`. -/
noncomputable def hullRight (x : Lamplighter F) : ℤ :=
  (hullFinset x).max' (hullFinset_nonempty x)

/-- Definitional unfolding of `hullLeft`. -/
theorem hullLeft_def (x : Lamplighter F) :
    hullLeft x = (hullFinset x).min' (hullFinset_nonempty x) := by rfl

/-- Definitional unfolding of `hullRight`. -/
theorem hullRight_def (x : Lamplighter F) :
    hullRight x = (hullFinset x).max' (hullFinset_nonempty x) := by rfl

/-- `hullLeft x` lies in `hullFinset x`. -/
theorem hullLeft_mem_hullFinset (x : Lamplighter F) : hullLeft x ∈ hullFinset x :=
  Finset.min'_mem _ _

/-- `hullRight x` lies in `hullFinset x`. -/
theorem hullRight_mem_hullFinset (x : Lamplighter F) : hullRight x ∈ hullFinset x :=
  Finset.max'_mem _ _

/-- `hullLeft x ≤ 0`. -/
theorem hullLeft_le_zero (x : Lamplighter F) : hullLeft x ≤ 0 :=
  Finset.min'_le _ _ (zero_mem_hullFinset x)

/-- `0 ≤ hullRight x`. -/
theorem zero_le_hullRight (x : Lamplighter F) : 0 ≤ hullRight x :=
  Finset.le_max' _ _ (zero_mem_hullFinset x)

/-- `hullLeft x ≤ cursor x`. -/
theorem hullLeft_le_cursor (x : Lamplighter F) : hullLeft x ≤ cursor x :=
  Finset.min'_le _ _ (cursor_mem_hullFinset x)

/-- `cursor x ≤ hullRight x`. -/
theorem cursor_le_hullRight (x : Lamplighter F) : cursor x ≤ hullRight x :=
  Finset.le_max' _ _ (cursor_mem_hullFinset x)

/-- `hullLeft x ≤ min 0 (cursor x)`. -/
theorem hullLeft_le_min_zero_cursor (x : Lamplighter F) :
    hullLeft x ≤ min 0 (cursor x) :=
  le_min (hullLeft_le_zero x) (hullLeft_le_cursor x)

/-- `max 0 (cursor x) ≤ hullRight x`. -/
theorem max_zero_cursor_le_hullRight (x : Lamplighter F) :
    max 0 (cursor x) ≤ hullRight x :=
  max_le (zero_le_hullRight x) (cursor_le_hullRight x)

/-- `hullLeft x ≤ hullRight x`. -/
theorem hullLeft_le_hullRight (x : Lamplighter F) : hullLeft x ≤ hullRight x :=
  (hullLeft_le_zero x).trans (zero_le_hullRight x)

/-- Every site in `lampSupport x` lies in `[hullLeft x, hullRight x]`. -/
theorem mem_Icc_hull_of_mem_lampSupport {x : Lamplighter F} {i : ℤ} (hi : i ∈ lampSupport x) :
    hullLeft x ≤ i ∧ i ≤ hullRight x :=
  ⟨Finset.min'_le _ _ (lampSupport_subset_hullFinset x hi),
    Finset.le_max' _ _ (lampSupport_subset_hullFinset x hi)⟩

/-- The hull length `L(x) = b(x) - a(x) ∈ ℕ`. -/
noncomputable def hullLength (x : Lamplighter F) : ℕ :=
  (hullRight x - hullLeft x).toNat

/-- Definitional unfolding of `hullLength`. -/
theorem hullLength_def (x : Lamplighter F) :
    hullLength x = (hullRight x - hullLeft x).toNat := by rfl

/-- Integer cast of `hullLength x` equals `hullRight x - hullLeft x`. -/
@[simp]
theorem coe_hullLength (x : Lamplighter F) :
    (hullLength x : ℤ) = hullRight x - hullLeft x :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (hullLeft_le_hullRight x))

/-- The left hull extension `e_-(x) = min(0, cursor x) - hullLeft x ∈ ℕ`. -/
noncomputable def leftExt (x : Lamplighter F) : ℕ :=
  (min 0 (cursor x) - hullLeft x).toNat

/-- The right hull extension `e_+(x) = hullRight x - max(0, cursor x) ∈ ℕ`. -/
noncomputable def rightExt (x : Lamplighter F) : ℕ :=
  (hullRight x - max 0 (cursor x)).toNat

/-- Integer cast of `leftExt x`. -/
@[simp]
theorem coe_leftExt (x : Lamplighter F) :
    (leftExt x : ℤ) = min 0 (cursor x) - hullLeft x :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (hullLeft_le_min_zero_cursor x))

/-- Integer cast of `rightExt x`. -/
@[simp]
theorem coe_rightExt (x : Lamplighter F) :
    (rightExt x : ℤ) = hullRight x - max 0 (cursor x) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (max_zero_cursor_le_hullRight x))

/-- Decomposition of hull length: `L(x) = |cursor x| + e_-(x) + e_+(x)`. -/
theorem hullLength_eq_abs_add_ext (x : Lamplighter F) :
    hullLength x = (cursor x).natAbs + leftExt x + rightExt x := by
  zify
  rw [coe_hullLength, coe_leftExt, coe_rightExt]
  have h : (|(cursor x)| : ℤ) = max 0 (cursor x) - min 0 (cursor x) := by
    cases le_total 0 (cursor x) with
    | inl h0 => simp [abs_of_nonneg h0, max_eq_right h0, min_eq_left h0]
    | inr h0 => simp [abs_of_nonpos h0, max_eq_left h0, min_eq_right h0]
  linarith

/-- `|cursor x| ≤ L(x)` for every `x ∈ L_F`. -/
theorem cursor_natAbs_le_hullLength (x : Lamplighter F) :
    (cursor x).natAbs ≤ hullLength x := by
  rw [hullLength_eq_abs_add_ext]
  omega

/-- If `leftExt x > 0`, then `hullLeft x` carries a nontrivial lamp. -/
theorem hullLeft_mem_lampSupport_of_leftExt_pos {x : Lamplighter F} (h : 0 < leftExt x) :
    hullLeft x ∈ lampSupport x := by
  have hlt : hullLeft x < min 0 (cursor x) := by
    have : (0 : ℤ) < leftExt x := Int.natCast_pos.mpr h
    rw [coe_leftExt] at this
    omega
  have hmem := hullLeft_mem_hullFinset x
  rw [hullFinset_def, Finset.mem_insert, Finset.mem_insert] at hmem
  rcases hmem with h0 | hj | hsupp
  · have := min_le_left (0 : ℤ) (cursor x); omega
  · have := min_le_right (0 : ℤ) (cursor x); omega
  · exact hsupp

/-- If `rightExt x > 0`, then `hullRight x` carries a nontrivial lamp. -/
theorem hullRight_mem_lampSupport_of_rightExt_pos {x : Lamplighter F} (h : 0 < rightExt x) :
    hullRight x ∈ lampSupport x := by
  have hlt : max 0 (cursor x) < hullRight x := by
    have : (0 : ℤ) < rightExt x := Int.natCast_pos.mpr h
    rw [coe_rightExt] at this
    omega
  have hmem := hullRight_mem_hullFinset x
  rw [hullFinset_def, Finset.mem_insert, Finset.mem_insert] at hmem
  rcases hmem with h0 | hj | hsupp
  · have := le_max_left (0 : ℤ) (cursor x); omega
  · have := le_max_right (0 : ℤ) (cursor x); omega
  · exact hsupp

/-- `hullLength 1 = 0`. -/
@[simp]
theorem hullLength_one : hullLength (1 : Lamplighter F) = 0 := by
  have hf : hullFinset (1 : Lamplighter F) = {0} := by
    ext i
    simp [hullFinset_def, lampSupport_def]
  have hl : hullLeft (1 : Lamplighter F) = 0 := by
    simp [hullLeft_def, hf]
  have hr : hullRight (1 : Lamplighter F) = 0 := by
    simp [hullRight_def, hf]
  simp [hullLength_def, hl, hr]

/-! ### 4. Cursor-Reversing Automorphism (Evenness Symmetry) -/

end LamplighterSetupContinued

section FlipAutDef

private def flipBase (F : Type*) [Group F] :
    RestrictedBase F (Multiplicative ℤ) ≃* RestrictedBase F (Multiplicative ℤ) where
  toFun f :=
    ⟨fun i ↦ (f : Multiplicative ℤ → F) i⁻¹, by
      rw [Subgroup.mem_restrictedPi]
      have hf : (Function.mulSupport (f : Multiplicative ℤ → F)).Finite :=
        RestrictedBase.mulSupport_finite f
      exact hf.preimage inv_injective.injOn⟩
  invFun f :=
    ⟨fun i ↦ (f : Multiplicative ℤ → F) i⁻¹, by
      rw [Subgroup.mem_restrictedPi]
      have hf : (Function.mulSupport (f : Multiplicative ℤ → F)).Finite :=
        RestrictedBase.mulSupport_finite f
      exact hf.preimage inv_injective.injOn⟩
  left_inv f := RestrictedBase.ext fun i ↦ by simp
  right_inv f := RestrictedBase.ext fun i ↦ by simp
  map_mul' _ _ := RestrictedBase.ext fun _ ↦ rfl

/-- The group automorphism of `L_F` inverting `t` and fixing `F`, sending `(η, j)` to
`(i ↦ η(-i), -j)`. -/
def flipAut (F : Type*) [Group F] : Lamplighter F ≃* Lamplighter F :=
  SemidirectProduct.congr (flipBase F) (MulEquiv.inv (Multiplicative ℤ)) fun γ ↦ by
    ext f i
    simp only [MulEquiv.trans_apply, RestrictedBase.shiftHom_apply_coe, MulEquiv.inv_apply]
    have h1 : ((flipBase F (RestrictedBase.shiftHom F (Multiplicative ℤ) (Multiplicative ℤ) γ f) :
        RestrictedBase F (Multiplicative ℤ)) : Multiplicative ℤ → F) i =
        (f : Multiplicative ℤ → F) (γ⁻¹ • i⁻¹) := by
      change ((RestrictedBase.shiftHom F (Multiplicative ℤ) (Multiplicative ℤ) γ f :
        RestrictedBase F (Multiplicative ℤ)) : Multiplicative ℤ → F) i⁻¹ = _
      exact RestrictedBase.shiftHom_apply_coe γ f i⁻¹
    have h2 : ((flipBase F f : RestrictedBase F (Multiplicative ℤ)) : Multiplicative ℤ → F)
        ((γ⁻¹)⁻¹ • i) = (f : Multiplicative ℤ → F) (((γ⁻¹)⁻¹ • i)⁻¹) := rfl
    rw [h1, h2]
    refine congrArg (fun k ↦ (f : Multiplicative ℤ → F) k) ?_
    change γ⁻¹ * i⁻¹ = (γ⁻¹⁻¹ * i)⁻¹
    simp [mul_inv_rev, mul_comm]

end FlipAutDef

section FlipAutLemmas

variable {F : Type*} [Group F]

/-- Coordinate evaluation of `(flipAut F x).left`. -/
@[simp, grind =]
theorem flipAut_left_apply (x : Lamplighter F) (i : Multiplicative ℤ) :
    ((flipAut F x).left : Multiplicative ℤ → F) i = (x.left : Multiplicative ℤ → F) i⁻¹ := by rfl

/-- Acting-group component of `flipAut F x`. -/
@[simp, grind =]
theorem flipAut_right (x : Lamplighter F) : (flipAut F x).right = x.right⁻¹ := by rfl

/-- `flipAut F` is an involution. -/
@[simp]
theorem flipAut_flipAut (x : Lamplighter F) : flipAut F (flipAut F x) = x := by
  apply SemidirectProduct.ext
  · exact RestrictedBase.ext fun i ↦ by simp
  · simp

/-- `flipAut F` sends `cursorShift` to `cursorShift⁻¹`. -/
@[simp]
theorem flipAut_cursorShift : flipAut F cursorShift = cursorShift⁻¹ := by
  apply SemidirectProduct.ext
  · exact RestrictedBase.ext fun i ↦ by simp
  · simp [cursorShift_inv]

/-- `flipAut F` fixes every lamp generator `lampGen c`. -/
@[simp]
theorem flipAut_lampGen (c : F) : flipAut F (lampGen c) = lampGen c := by
  apply SemidirectProduct.ext
  · refine RestrictedBase.ext fun i ↦ ?_
    rw [flipAut_left_apply, lampGen_left]
    by_cases hi : i = 1
    · subst hi; simp
    · simp [hi, inv_ne_one.mpr hi]
  · simp

/-- `flipAut F` negates `cursor`. -/
@[simp]
theorem cursor_flipAut (x : Lamplighter F) : cursor (flipAut F x) = -cursor x := by
  simp [cursor_def]

/-- `flipAut F` negates every site in `lampSupport`. -/
theorem lampSupport_flipAut (x : Lamplighter F) :
    lampSupport (flipAut F x) = (lampSupport x).map ⟨Neg.neg, neg_injective⟩ := by
  ext i
  simp only [mem_lampSupport_iff, flipAut_left_apply, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro h
    refine ⟨-i, ?_, neg_neg i⟩
    simpa [ofAdd_neg] using h
  · rintro ⟨k, hk, rfl⟩
    simpa [ofAdd_neg] using hk

/-- `flipAut F` preserves `lampCount`. -/
@[simp]
theorem lampCount_flipAut (x : Lamplighter F) : lampCount (flipAut F x) = lampCount x := by
  rw [lampCount_def, lampSupport_flipAut, Finset.card_map, lampCount_def]

/-- `flipAut F` preserves `hullLength`. -/
@[simp]
theorem hullLength_flipAut (x : Lamplighter F) : hullLength (flipAut F x) = hullLength x := by
  have hset : hullFinset (flipAut F x) = (hullFinset x).map ⟨Neg.neg, neg_injective⟩ := by
    ext i
    simp only [hullFinset_def, cursor_flipAut, lampSupport_flipAut, Finset.mem_insert,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨cursor x, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨k, Or.inr (Or.inr hk), rfl⟩
    · rintro ⟨k, rfl | rfl | hk, rfl⟩
      · left; simp
      · right; left; rfl
      · right; right; exact ⟨k, hk, rfl⟩
  have hmin : hullLeft (flipAut F x) = -hullRight x := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by rw [hset]; exact Finset.mem_map.mpr ⟨hullRight x,
        hullRight_mem_hullFinset x, rfl⟩)
    · rw [hullLeft_def, Finset.le_min'_iff]
      intro y hy
      rw [hset, Finset.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact neg_le_neg (Finset.le_max' _ _ hz)
  have hmax : hullRight (flipAut F x) = -hullLeft x := by
    apply le_antisymm
    · rw [hullRight_def, Finset.max'_le_iff]
      intro y hy
      rw [hset, Finset.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact neg_le_neg (Finset.min'_le _ _ hz)
    · exact Finset.le_max' _ _ (by rw [hset]; exact Finset.mem_map.mpr ⟨hullLeft x,
        hullLeft_mem_hullFinset x, rfl⟩)
  zify
  rw [coe_hullLength, coe_hullLength, hmin, hmax]
  ring

/-- `flipAut F` maps `stdGenFinset F` onto itself. -/
theorem image_flipAut_stdGenFinset [Fintype F] :
    (flipAut F : Lamplighter F → Lamplighter F) '' (stdGenFinset F : Set (Lamplighter F)) =
      (stdGenFinset F : Set (Lamplighter F)) := by
  ext y
  simp only [Set.mem_image, Finset.mem_coe, mem_stdGenFinset_iff]
  constructor
  · rintro ⟨x, rfl | rfl | ⟨c, hc, rfl⟩, rfl⟩
    · right; left; exact flipAut_cursorShift
    · left; rw [map_inv, flipAut_cursorShift, inv_inv]
    · right; right; exact ⟨c, hc, (flipAut_lampGen c).symm⟩
  · rintro (rfl | rfl | ⟨c, hc, rfl⟩)
    · exact ⟨cursorShift⁻¹, Or.inr (Or.inl rfl), by rw [map_inv, flipAut_cursorShift, inv_inv]⟩
    · exact ⟨cursorShift, Or.inl rfl, flipAut_cursorShift⟩
    · exact ⟨lampGen c, Or.inr (Or.inr ⟨c, hc, rfl⟩), flipAut_lampGen c⟩

/-- `flipAut F` preserves word length with respect to `stdGenFinset F`. -/
@[simp]
theorem wordLength_flipAut [Fintype F] (x : Lamplighter F) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) (flipAut F x) =
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x := by
  have hle : ∀ y : Lamplighter F,
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) (flipAut F y) ≤
        Group.wordLength (stdGenFinset F : Set (Lamplighter F)) y := by
    intro y
    have hmem : y ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^
        Group.wordLength (stdGenFinset F : Set (Lamplighter F)) y :=
      Group.mem_symmUnit_pow_wordLength closure_stdGenFinset_eq_top y
    have hsymm : (flipAut F : Lamplighter F → Lamplighter F) ''
        Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) =
        Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) := by
      ext z
      simp only [Set.mem_image, Group.mem_symmUnit_iff, Finset.mem_coe]
      constructor
      · rintro ⟨w, hw | hw | rfl, rfl⟩
        · left
          have : flipAut F w ∈ (flipAut F : Lamplighter F → Lamplighter F) ''
              (stdGenFinset F : Set (Lamplighter F)) := ⟨w, hw, rfl⟩
          rwa [image_flipAut_stdGenFinset] at this
        · right; left
          have : flipAut F w⁻¹ ∈ (flipAut F : Lamplighter F → Lamplighter F) ''
              (stdGenFinset F : Set (Lamplighter F)) := ⟨w⁻¹, hw, rfl⟩
          rw [image_flipAut_stdGenFinset] at this
          simpa [map_inv] using this
        · right; right; simp
      · intro hz
        refine ⟨flipAut F z, ?_, flipAut_flipAut z⟩
        rcases hz with hz | hz | rfl
        · left
          have : flipAut F z ∈ (flipAut F : Lamplighter F → Lamplighter F) ''
              (stdGenFinset F : Set (Lamplighter F)) := ⟨z, hz, rfl⟩
          rwa [image_flipAut_stdGenFinset] at this
        · right; left
          have : flipAut F z⁻¹ ∈ (flipAut F : Lamplighter F → Lamplighter F) ''
              (stdGenFinset F : Set (Lamplighter F)) := ⟨z⁻¹, hz, rfl⟩
          rw [image_flipAut_stdGenFinset] at this
          simpa [map_inv] using this
        · right; right; simp
    have hpow : flipAut F y ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^
        Group.wordLength (stdGenFinset F : Set (Lamplighter F)) y := by
      have h1 : flipAut F y ∈ (flipAut F : Lamplighter F →* Lamplighter F) ''
          (Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^
            Group.wordLength (stdGenFinset F : Set (Lamplighter F)) y) := ⟨y, hmem, rfl⟩
      rw [Set.image_pow] at h1
      simpa [hsymm] using h1
    exact Group.wordLength_le_of_mem_symmUnit_pow hpow
  exact le_antisymm (hle x) (by simpa using hle (flipAut F x))

/-- Fiber counts in `L_F` are even in `j`: `N_{-j}(n) = N_j(n)`. -/
theorem fiberCount_neg_lamplighter [Fintype F] (j : ℤ) (n : ℕ) :
    fiberCount (stdGenFinset F) cursorHom (-j) n = fiberCount (stdGenFinset F) cursorHom j n := by
  classical
  rw [← card_fiberFinset, ← card_fiberFinset]
  refine Finset.card_bij (fun x _ ↦ flipAut F x) ?_ ?_ ?_
  · intro x hx
    rw [mem_fiberFinset_iff] at hx ⊢
    refine ⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top _, ?_, ?_⟩
    · rw [wordLength_flipAut]; exact hx.2.1
    · rw [toAdd_cursorHom, cursor_flipAut]
      have hx' : cursor x = -j := hx.2.2
      rw [hx', neg_neg]
  · intro x _ y _ hxy
    exact (flipAut F).injective hxy
  · intro y hy
    refine ⟨flipAut F y, ?_, flipAut_flipAut y⟩
    rw [mem_fiberFinset_iff] at hy ⊢
    refine ⟨(closure_stdGenFinset_eq_top (F := F)).symm ▸ Subgroup.mem_top _, ?_, ?_⟩
    · rw [wordLength_flipAut]; exact hy.2.1
    · rw [toAdd_cursorHom, cursor_flipAut]
      have hy' : cursor y = j := hy.2.2
      rw [hy']

/-- Sphere fiber counts in `L_F` are even in `j`: `S_{-j}(n) = S_j(n)`. -/
theorem sphereFiberCount_neg_lamplighter [Fintype F] (j : ℤ) (n : ℕ) :
    sphereFiberCount (stdGenFinset F) cursorHom (-j) n =
      sphereFiberCount (stdGenFinset F) cursorHom j n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sphereFiberCount_succ_eq_sub, sphereFiberCount_succ_eq_sub,
      fiberCount_neg_lamplighter (F := F), fiberCount_neg_lamplighter (F := F)]

end FlipAutLemmas

end Papers.arxiv_2607_21658
