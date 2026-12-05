module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2603_29435.Basic

/-!
# Reverse and skew plane partitions, box duality, and formal hook factors

This module develops reverse and skew plane partitions of a Young diagram shape, their fixed-size
finiteness, box duality inside `[0, N] × [0, N]`, concrete Figure 1 witnesses, and the formal
multivariable and univariate power series monomials and hook factors used in the generating series
identities.

## Main declarations

* `ReversePlanePartition`: reverse plane partitions of shape `μ`, with `size`, partial order,
  `OrderBot`, and `Fintype` for fixed size.
* `SkewPlanePartition`, `SkewPlanePartition.SupportedInBox`: skew plane partitions outside `μ`,
  with `support`, `size`, `Fintype` for fixed size, and box containment bounds.
* `fig1Shape`, `mem_fig1Shape`, `example_fig1_witnesses`: concrete Young diagram `(3, 2, 2, 1)`
  with a reverse plane partition of size `21` and a skew plane partition of size `23`.
* `dualDiagram`, `card_dualDiagram`, `sppInBoxEquivDualRpp`, `sppInBoxEquivDualRpp_size`,
  `cellContent_dual`, `internalHook_dualDiagram`, `contentSet_internalHook_dual`: box-duality
  Young diagram and bijection between bounded skew plane partitions and dual reverse plane
  partitions.
* `gridMonomial`, `rppGridExp`, `sppGridExp`, `contentExpOfFinset`, `hookContentMonomial`,
  `hookContentFactor`, `rppContentExp`, `sppContentExp`, `refinedHookMonomial`,
  `refinedHookFactor`, `unrefinedHookFactor`: formal power series monomials and hook factors.

## Source correspondence

* §2.1, Definition `def: spp`, Figure `fig:my_label`: `ReversePlanePartition`,
  `SkewPlanePartition`, `fig1Shape`, `example_fig1_witnesses`.
* §2.2, `eqn:multvar`, proof of `prop: gen series unrefined multiv`: `dualDiagram`,
  `sppInBoxEquivDualRpp`, `hookContentMonomial`, `hookContentFactor`, `rppContentExp`,
  `sppContentExp`, `refinedHookFactor`, `unrefinedHookFactor`.

## Formalization Notes

None. Note that under the box-duality transformation `(l, k) ↦ (N - l, N - k)` of §2.2, cell
content is negated (`cellContent_dual`, `contentSet_internalHook_dual`).
-/

@[expose] public section

namespace Papers.arxiv_2603_29435

/-! ### Reverse and skew plane partitions -/

/-- A reverse plane partition of shape `μ`: a filling of the cells of `μ` by natural numbers
that is weakly increasing along rows and down columns, extended canonically by `0` outside `μ`. -/
@[ext]
structure ReversePlanePartition (μ : YoungDiagram) where
  /-- The entry at cell `(i, j)`. -/
  entry : ℕ → ℕ → ℕ
  /-- Entries outside `μ` vanish. -/
  zero_of_notMem : ∀ ⦃c : ℕ × ℕ⦄, c ∉ μ → entry c.1 c.2 = 0
  /-- Entries are weakly increasing along rows and columns inside `μ`. -/
  monotone_mem : ∀ ⦃c₁ c₂ : ℕ × ℕ⦄, c₁ ∈ μ → c₂ ∈ μ → c₁ ≤ c₂ → entry c₁.1 c₁.2 ≤ entry c₂.1 c₂.2

namespace ReversePlanePartition

instance instCoeFun (μ : YoungDiagram) : CoeFun (ReversePlanePartition μ) (fun _ ↦ ℕ → ℕ → ℕ) where
  coe m := m.entry

@[simp]
theorem coe_mk {μ : YoungDiagram} (f : ℕ → ℕ → ℕ)
    (h1 : ∀ ⦃c : ℕ × ℕ⦄, c ∉ μ → f c.1 c.2 = 0)
    (h2 : ∀ ⦃c₁ c₂ : ℕ × ℕ⦄, c₁ ∈ μ → c₂ ∈ μ → c₁ ≤ c₂ → f c₁.1 c₁.2 ≤ f c₂.1 c₂.2) :
    ((⟨f, h1, h2⟩ : ReversePlanePartition μ) : ℕ → ℕ → ℕ) = f := rfl

theorem ext_of_mem {μ : YoungDiagram} {m₁ m₂ : ReversePlanePartition μ}
    (h : ∀ c ∈ μ.cells, m₁.entry c.1 c.2 = m₂.entry c.1 c.2) : m₁ = m₂ := by
  ext i j
  by_cases hij : (i, j) ∈ μ
  · exact h (i, j) hij
  · rw [m₁.zero_of_notMem hij, m₂.zero_of_notMem hij]

instance instDecidableEq (μ : YoungDiagram) : DecidableEq (ReversePlanePartition μ) :=
  fun m₁ m₂ ↦ decidable_of_iff (∀ c ∈ μ.cells, m₁.entry c.1 c.2 = m₂.entry c.1 c.2)
    ⟨ext_of_mem, fun h _ _ ↦ h ▸ rfl⟩

instance instPartialOrder (μ : YoungDiagram) : PartialOrder (ReversePlanePartition μ) where
  le m₁ m₂ := ∀ i j, m₁.entry i j ≤ m₂.entry i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h12 h23 i j := (h12 i j).trans (h23 i j)
  le_antisymm _ _ h12 h21 := by ext i j; exact le_antisymm (h12 i j) (h21 i j)

instance instOrderBot (μ : YoungDiagram) : OrderBot (ReversePlanePartition μ) where
  bot := ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ le_rfl⟩
  bot_le _ _ _ := Nat.zero_le _

instance instInhabited (μ : YoungDiagram) : Inhabited (ReversePlanePartition μ) := ⟨⊥⟩

@[simp]
theorem bot_entry (μ : YoungDiagram) (i j : ℕ) : (⊥ : ReversePlanePartition μ).entry i j = 0 := rfl

/-- The size `|m| = ∑_{□ ∈ μ} m_□` of a reverse plane partition. -/
def size {μ : YoungDiagram} (m : ReversePlanePartition μ) : ℕ :=
  ∑ c ∈ μ.cells, m.entry c.1 c.2

theorem size_def {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    m.size = ∑ c ∈ μ.cells, m.entry c.1 c.2 := rfl

@[simp]
theorem size_bot (μ : YoungDiagram) : (⊥ : ReversePlanePartition μ).size = 0 := by simp [size]

theorem entry_le_size {μ : YoungDiagram} (m : ReversePlanePartition μ) (i j : ℕ) :
    m.entry i j ≤ m.size := by
  by_cases hij : (i, j) ∈ μ
  · exact Finset.single_le_sum (f := fun c : ℕ × ℕ ↦ m.entry c.1 c.2) (fun _ _ ↦ Nat.zero_le _) hij
  · rw [m.zero_of_notMem hij]; exact Nat.zero_le _

theorem size_eq_zero_iff {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    m.size = 0 ↔ m = ⊥ := by
  constructor
  · intro hm; rw [size, Finset.sum_eq_zero_iff] at hm; exact ext_of_mem fun c hc ↦ hm c hc
  · rintro rfl; exact size_bot μ

instance instFiniteSubtypeSize (μ : YoungDiagram) (k : ℕ) :
    Finite {m : ReversePlanePartition μ // m.size = k} := by
  refine Finite.of_injective (β := μ.cells → Fin (k + 1))
    (fun m c ↦ ⟨m.1.entry c.1.1 c.1.2, Nat.lt_succ_of_le
      ((m.1.entry_le_size c.1.1 c.1.2).trans_eq m.2)⟩) ?_
  intro m₁ m₂ h; apply Subtype.ext; apply ext_of_mem
  intro c hc; exact congrArg Fin.val (congrFun h ⟨c, hc⟩)

noncomputable instance instFintypeSubtypeSize (μ : YoungDiagram) (k : ℕ) :
    Fintype {m : ReversePlanePartition μ // m.size = k} := Fintype.ofFinite _

end ReversePlanePartition

/-- A skew plane partition of shape `ℤ_{≥0}^2 \ μ`: a finitely supported filling outside `μ` by
natural numbers that is weakly decreasing along rows and columns outside `μ`, extended canonically
by `0` inside `μ`. -/
@[ext]
structure SkewPlanePartition (μ : YoungDiagram) where
  /-- The entry at cell `(i, j)`. -/
  entry : ℕ → ℕ → ℕ
  /-- Entries inside `μ` vanish. -/
  zero_of_mem : ∀ ⦃c : ℕ × ℕ⦄, c ∈ μ → entry c.1 c.2 = 0
  /-- Entries are weakly decreasing along rows and columns outside `μ`. -/
  antitone_notMem :
    ∀ ⦃c₁ c₂ : ℕ × ℕ⦄, c₁ ∉ μ → c₂ ∉ μ → c₁ ≤ c₂ → entry c₂.1 c₂.2 ≤ entry c₁.1 c₁.2
  /-- Only finitely many entries are nonzero. -/
  finite_support : {c : ℕ × ℕ | entry c.1 c.2 ≠ 0}.Finite

namespace SkewPlanePartition

instance instCoeFun (μ : YoungDiagram) : CoeFun (SkewPlanePartition μ) (fun _ ↦ ℕ → ℕ → ℕ) where
  coe n := n.entry

@[simp]
theorem coe_mk {μ : YoungDiagram} (f : ℕ → ℕ → ℕ)
    (h1 : ∀ ⦃c : ℕ × ℕ⦄, c ∈ μ → f c.1 c.2 = 0)
    (h2 : ∀ ⦃c₁ c₂ : ℕ × ℕ⦄, c₁ ∉ μ → c₂ ∉ μ → c₁ ≤ c₂ → f c₂.1 c₂.2 ≤ f c₁.1 c₁.2)
    (h3 : {c : ℕ × ℕ | f c.1 c.2 ≠ 0}.Finite) :
    ((⟨f, h1, h2, h3⟩ : SkewPlanePartition μ) : ℕ → ℕ → ℕ) = f := rfl

/-- The finite set of cells where a skew plane partition is nonzero. -/
noncomputable def support {μ : YoungDiagram} (n : SkewPlanePartition μ) : Finset (ℕ × ℕ) :=
  n.finite_support.toFinset

@[simp, grind =]
theorem mem_support {μ : YoungDiagram} {n : SkewPlanePartition μ} {c : ℕ × ℕ} :
    c ∈ n.support ↔ n.entry c.1 c.2 ≠ 0 := Set.Finite.mem_toFinset _

theorem notMem_of_mem_support {μ : YoungDiagram} {n : SkewPlanePartition μ} {c : ℕ × ℕ}
    (hc : c ∈ n.support) : c ∉ μ := by
  rw [mem_support] at hc; intro hmem; exact hc (n.zero_of_mem hmem)

noncomputable instance instDecidableEq (μ : YoungDiagram) : DecidableEq (SkewPlanePartition μ) :=
  fun n₁ n₂ ↦ Classical.propDecidable (n₁ = n₂)

instance instPartialOrder (μ : YoungDiagram) : PartialOrder (SkewPlanePartition μ) where
  le n₁ n₂ := ∀ i j, n₁.entry i j ≤ n₂.entry i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h12 h23 i j := (h12 i j).trans (h23 i j)
  le_antisymm _ _ h12 h21 := by ext i j; exact le_antisymm (h12 i j) (h21 i j)

instance instOrderBot (μ : YoungDiagram) : OrderBot (SkewPlanePartition μ) where
  bot := ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ le_rfl, by simp⟩
  bot_le _ _ _ := Nat.zero_le _

instance instInhabited (μ : YoungDiagram) : Inhabited (SkewPlanePartition μ) := ⟨⊥⟩

@[simp]
theorem bot_entry (μ : YoungDiagram) (i j : ℕ) : (⊥ : SkewPlanePartition μ).entry i j = 0 := rfl

/-- The size `|n| = ∑_{□ ∉ μ} n_□` of a skew plane partition. -/
noncomputable def size {μ : YoungDiagram} (n : SkewPlanePartition μ) : ℕ :=
  ∑ c ∈ n.support, n.entry c.1 c.2

theorem size_def {μ : YoungDiagram} (n : SkewPlanePartition μ) :
    n.size = ∑ c ∈ n.support, n.entry c.1 c.2 := rfl

@[simp]
theorem size_bot (μ : YoungDiagram) : (⊥ : SkewPlanePartition μ).size = 0 := by
  have hsup : (⊥ : SkewPlanePartition μ).support = ∅ := by ext c; simp [mem_support]
  simp [size, hsup]

theorem size_eq_sum_of_subset {μ : YoungDiagram} (n : SkewPlanePartition μ)
    {s : Finset (ℕ × ℕ)} (hs : n.support ⊆ s) :
    n.size = ∑ c ∈ s, n.entry c.1 c.2 := by
  rw [size, ← Finset.sum_subset hs]
  intro c _ hc; by_contra hne; exact hc (mem_support.mpr hne)

theorem entry_le_size {μ : YoungDiagram} (n : SkewPlanePartition μ) (i j : ℕ) :
    n.entry i j ≤ n.size := by
  by_cases hij : n.entry i j = 0
  · rw [hij]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun c : ℕ × ℕ ↦ n.entry c.1 c.2) (fun _ _ ↦ Nat.zero_le _)
      (mem_support (c := (i, j)).mpr hij)

theorem size_eq_zero_iff {μ : YoungDiagram} (n : SkewPlanePartition μ) :
    n.size = 0 ↔ n = ⊥ := by
  constructor
  · intro hn; ext i j; by_contra hne
    have hge : 1 ≤ n.entry i j := Nat.pos_of_ne_zero hne
    have hle := n.entry_le_size i j; omega
  · rintro rfl; exact size_bot μ

theorem externalHook_subset_support {μ : YoungDiagram} {n : SkewPlanePartition μ} {c : ℕ × ℕ}
    (hc : n.entry c.1 c.2 ≠ 0) : externalHook μ c ⊆ n.support := by
  have hcnot : c ∉ μ := fun hm ↦ hc (n.zero_of_mem hm)
  intro d hd; rw [mem_externalHook] at hd
  have hle : d ≤ c := by
    rcases hd.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.le, h2⟩
    · exact ⟨h1, h2.le⟩
  have hge := n.antitone_notMem hd.1 hcnot hle
  rw [mem_support]; omega

theorem extHookLength_le_size_of_ne_zero {μ : YoungDiagram} {n : SkewPlanePartition μ}
    {c : ℕ × ℕ} (hc : n.entry c.1 c.2 ≠ 0) : extHookLength μ c ≤ n.size := by
  have hcnot : c ∉ μ := fun hm ↦ hc (n.zero_of_mem hm)
  calc
    extHookLength μ c = (externalHook μ c).card := (card_externalHook_of_notMem hcnot).symm
    _ ≤ n.support.card := Finset.card_le_card (externalHook_subset_support hc)
    _ = ∑ _ ∈ n.support, 1 := by simp
    _ ≤ ∑ d ∈ n.support, n.entry d.1 d.2 := Finset.sum_le_sum fun d hd ↦ by
      rw [mem_support] at hd; omega
    _ = n.size := rfl

theorem fst_lt_colLen_add_size_of_ne_zero {μ : YoungDiagram} {n : SkewPlanePartition μ}
    {i j : ℕ} (hc : n.entry i j ≠ 0) : i < μ.colLen 0 + n.size := by
  have hhook := extHookLength_le_size_of_ne_zero (c := (i, j)) hc
  have hleg : extLegLength μ (i, j) < extHookLength μ (i, j) := by rw [extHookLength_def]; omega
  have hcol : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j (Nat.zero_le _)
  rw [extLegLength_eq] at hleg
  dsimp only at hleg
  omega

theorem snd_lt_rowLen_add_size_of_ne_zero {μ : YoungDiagram} {n : SkewPlanePartition μ}
    {i j : ℕ} (hc : n.entry i j ≠ 0) : j < μ.rowLen 0 + n.size := by
  have hhook := extHookLength_le_size_of_ne_zero (c := (i, j)) hc
  have harm : extArmLength μ (i, j) < extHookLength μ (i, j) := by rw [extHookLength_def]; omega
  have hrow : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le _)
  rw [extArmLength_eq] at harm
  dsimp only at harm
  omega

instance instFiniteSubtypeSize (μ : YoungDiagram) (k : ℕ) :
    Finite {n : SkewPlanePartition μ // n.size = k} := by
  refine Finite.of_injective (β := Fin (μ.colLen 0 + k) × Fin (μ.rowLen 0 + k) → Fin (k + 1))
    (fun n p ↦ ⟨n.1.entry p.1.1 p.2.1, Nat.lt_succ_of_le
      ((n.1.entry_le_size p.1.1 p.2.1).trans_eq n.2)⟩) ?_
  intro n₁ n₂ h; apply Subtype.ext; ext i j
  by_cases hi : i < μ.colLen 0 + k
  · by_cases hj : j < μ.rowLen 0 + k
    · exact congrArg Fin.val (congrFun h (⟨i, hi⟩, ⟨j, hj⟩))
    · have h1 : n₁.1.entry i j = 0 := by
        by_contra hne; exact hj ((snd_lt_rowLen_add_size_of_ne_zero hne).trans_eq (by simp [n₁.2]))
      have h2 : n₂.1.entry i j = 0 := by
        by_contra hne; exact hj ((snd_lt_rowLen_add_size_of_ne_zero hne).trans_eq (by simp [n₂.2]))
      rw [h1, h2]
  · have h1 : n₁.1.entry i j = 0 := by
      by_contra hne; exact hi ((fst_lt_colLen_add_size_of_ne_zero hne).trans_eq (by simp [n₁.2]))
    have h2 : n₂.1.entry i j = 0 := by
      by_contra hne; exact hi ((fst_lt_colLen_add_size_of_ne_zero hne).trans_eq (by simp [n₂.2]))
    rw [h1, h2]

noncomputable instance instFintypeSubtypeSize (μ : YoungDiagram) (k : ℕ) :
    Fintype {n : SkewPlanePartition μ // n.size = k} := Fintype.ofFinite _

/-- Predicate that a skew plane partition `n` is supported in the box `[0, N] × [0, N]`. -/
def SupportedInBox {μ : YoungDiagram} (N : ℕ) (n : SkewPlanePartition μ) : Prop :=
  ∀ i j, (N < i ∨ N < j) → n.entry i j = 0

theorem supportedInBox_def {μ : YoungDiagram} (N : ℕ) (n : SkewPlanePartition μ) :
    n.SupportedInBox N ↔ ∀ i j, (N < i ∨ N < j) → n.entry i j = 0 := Iff.rfl

theorem supportedInBox_iff_support_subset {μ : YoungDiagram} {N : ℕ}
    {n : SkewPlanePartition μ} :
    n.SupportedInBox N ↔ n.support ⊆ Finset.Iic N ×ˢ Finset.Iic N := by
  simp only [SupportedInBox, Finset.subset_iff, mem_support, Finset.mem_product, Finset.mem_Iic]
  constructor
  · rintro h ⟨i, j⟩ hne; by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot; exact hne (h i j hnot)
  · intro h i j hij; by_contra hne
    have := h (x := (i, j)) hne; omega

theorem exists_supportedInBox {μ : YoungDiagram} (n : SkewPlanePartition μ) :
    ∃ N : ℕ, n.SupportedInBox N := by
  refine ⟨μ.colLen 0 + μ.rowLen 0 + n.size, fun i j hij ↦ ?_⟩
  by_contra hne
  have h1 := fst_lt_colLen_add_size_of_ne_zero hne
  have h2 := snd_lt_rowLen_add_size_of_ne_zero hne; omega

end SkewPlanePartition

/-! ### Concrete Figure 1 witnesses -/

private theorem antitone_notMem_of_steps (μ : YoungDiagram) (g : ℕ → ℕ → ℕ)
    (hrow : ∀ i j, (i, j) ∉ μ → g i (j + 1) ≤ g i j)
    (hcol : ∀ i j, (i, j) ∉ μ → g (i + 1) j ≤ g i j)
    {c₁ c₂ : ℕ × ℕ} (hc₁ : c₁ ∉ μ) (hle : c₁ ≤ c₂) : g c₂.1 c₂.2 ≤ g c₁.1 c₁.2 := by
  rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hle.1
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hle.2
  clear hle
  calc
    g (i₁ + k₁) (j₁ + k₂) ≤ g i₁ (j₁ + k₂) := by
      induction k₁ with
      | zero => simp
      | succ m ih =>
        refine le_trans (hcol (i₁ + m) (j₁ + k₂) ?_) ih
        exact fun hm ↦ hc₁ (μ.up_left_mem (Nat.le_add_right _ _) (Nat.le_add_right _ _) hm)
    _ ≤ g i₁ j₁ := by
      induction k₂ with
      | zero => simp
      | succ m ih =>
        refine le_trans (hrow i₁ (j₁ + m) ?_) ih
        exact fun hm ↦ hc₁ (μ.up_left_mem le_rfl (Nat.le_add_right _ _) hm)

private theorem monotone_mem_of_steps (μ : YoungDiagram) (f : ℕ → ℕ → ℕ)
    (hrow : ∀ i j, (i, j + 1) ∈ μ → f i j ≤ f i (j + 1))
    (hcol : ∀ i j, (i + 1, j) ∈ μ → f i j ≤ f (i + 1) j)
    {c₁ c₂ : ℕ × ℕ} (hc₂ : c₂ ∈ μ) (hle : c₁ ≤ c₂) : f c₁.1 c₁.2 ≤ f c₂.1 c₂.2 := by
  rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hle.1
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hle.2
  clear hle
  calc
    f i₁ j₁ ≤ f i₁ (j₁ + k₂) := by
      induction k₂ with
      | zero => simp
      | succ m ih =>
        have hm : (i₁, j₁ + m + 1) ∈ μ :=
          μ.up_left_mem (Nat.le_add_right _ _) (by omega) hc₂
        exact le_trans (ih (μ.up_left_mem le_rfl (by omega) hc₂)) (hrow i₁ (j₁ + m) hm)
    _ ≤ f (i₁ + k₁) (j₁ + k₂) := by
      induction k₁ with
      | zero => simp
      | succ m ih =>
        have hm : (i₁ + m + 1, j₁ + k₂) ∈ μ :=
          μ.up_left_mem (by omega) le_rfl hc₂
        exact le_trans (ih (μ.up_left_mem (by omega) le_rfl hc₂)) (hcol (i₁ + m) (j₁ + k₂) hm)

private def fig1RppFn : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 5
  | 1, 0 => 1 | 1, 1 => 2
  | 2, 0 => 1 | 2, 1 => 4
  | 3, 0 => 7
  | _, _ => 0

private def fig1SppFn : ℕ → ℕ → ℕ
  | 0, 3 => 3 | 0, 4 => 1 | 0, 5 => 1
  | 1, 2 => 5 | 1, 3 => 2 | 1, 4 => 1
  | 2, 2 => 4
  | 3, 1 => 3 | 3, 2 => 2
  | 4, 0 => 1
  | _, _ => 0

/-- The Young diagram `(3, 2, 2, 1)` of size `8` from Figure 1. -/
def fig1Shape : YoungDiagram :=
  YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide)

theorem mem_fig1Shape (i j : ℕ) : (i, j) ∈ fig1Shape ↔
    (i = 0 ∧ j < 3) ∨ (i = 1 ∧ j < 2) ∨ (i = 2 ∧ j < 2) ∨ (i = 3 ∧ j < 1) := by
  rw [fig1Shape, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    rcases i with _ | _ | _ | _ | i
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr (Or.inl ⟨rfl, hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hj⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hj⟩))
    · change i + 4 < 4 at hi; omega
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact ⟨by dsimp; omega, hj⟩
    · exact ⟨by dsimp; omega, hj⟩
    · exact ⟨by dsimp; omega, hj⟩
    · exact ⟨by dsimp; omega, hj⟩

/-- The Young diagram `(3, 2, 2, 1)` of size `8`, its reverse plane partition of size `21`,
and its skew plane partition of size `23`. -/
theorem example_fig1_witnesses :
    ∃ (m : ReversePlanePartition fig1Shape) (n : SkewPlanePartition fig1Shape),
      fig1Shape.card = 8 ∧ m.size = 21 ∧ n.size = 23 := by
  have hm_row : ∀ i j, (i, j + 1) ∈ fig1Shape → fig1RppFn i j ≤ fig1RppFn i (j + 1) := by
    intro i j hmem; rw [mem_fig1Shape] at hmem
    have hb : i < 4 ∧ j < 2 := by omega
    have hdec : ∀ a : Fin 4, ∀ b : Fin 2,
        ((a.1 = 0 ∧ b.1 + 1 < 3) ∨ (a.1 = 1 ∧ b.1 + 1 < 2) ∨ (a.1 = 2 ∧ b.1 + 1 < 2) ∨
          (a.1 = 3 ∧ b.1 + 1 < 1)) → fig1RppFn a.1 b.1 ≤ fig1RppFn a.1 (b.1 + 1) := by decide
    exact hdec ⟨i, hb.1⟩ ⟨j, hb.2⟩ hmem
  have hm_col : ∀ i j, (i + 1, j) ∈ fig1Shape → fig1RppFn i j ≤ fig1RppFn (i + 1) j := by
    intro i j hmem; rw [mem_fig1Shape] at hmem
    have hb : i < 3 ∧ j < 2 := by omega
    have hdec : ∀ a : Fin 3, ∀ b : Fin 2,
        ((a.1 + 1 = 0 ∧ b.1 < 3) ∨ (a.1 + 1 = 1 ∧ b.1 < 2) ∨ (a.1 + 1 = 2 ∧ b.1 < 2) ∨
          (a.1 + 1 = 3 ∧ b.1 < 1)) → fig1RppFn a.1 b.1 ≤ fig1RppFn (a.1 + 1) b.1 := by decide
    exact hdec ⟨i, hb.1⟩ ⟨j, hb.2⟩ hmem
  let m : ReversePlanePartition fig1Shape :=
    { entry := fig1RppFn
      zero_of_notMem := by
        rintro ⟨i, j⟩ hnot; rw [mem_fig1Shape] at hnot
        rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
          first | rfl | exact (hnot (by omega)).elim
      monotone_mem := fun _ _ _ h2 hle ↦
        monotone_mem_of_steps fig1Shape fig1RppFn hm_row hm_col h2 hle }
  have hrow : ∀ i j, (i, j) ∉ fig1Shape → fig1SppFn i (j + 1) ≤ fig1SppFn i j := by
    intro i j hnot; rw [mem_fig1Shape] at hnot
    by_cases hb : i < 5 ∧ j < 5
    · have hdec : ∀ a : Fin 5, ∀ b : Fin 5,
          ¬((a.1 = 0 ∧ b.1 < 3) ∨ (a.1 = 1 ∧ b.1 < 2) ∨ (a.1 = 2 ∧ b.1 < 2) ∨
            (a.1 = 3 ∧ b.1 < 1)) → fig1SppFn a.1 (b.1 + 1) ≤ fig1SppFn a.1 b.1 := by decide
      exact hdec ⟨i, hb.1⟩ ⟨j, hb.2⟩ hnot
    · rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j <;>
        simp [fig1SppFn] <;> omega
  have hcol : ∀ i j, (i, j) ∉ fig1Shape → fig1SppFn (i + 1) j ≤ fig1SppFn i j := by
    intro i j hnot; rw [mem_fig1Shape] at hnot
    by_cases hb : i < 4 ∧ j < 6
    · have hdec : ∀ a : Fin 4, ∀ b : Fin 6,
          ¬((a.1 = 0 ∧ b.1 < 3) ∨ (a.1 = 1 ∧ b.1 < 2) ∨ (a.1 = 2 ∧ b.1 < 2) ∨
            (a.1 = 3 ∧ b.1 < 1)) → fig1SppFn (a.1 + 1) b.1 ≤ fig1SppFn a.1 b.1 := by decide
      exact hdec ⟨i, hb.1⟩ ⟨j, hb.2⟩ hnot
    · rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | _ | j <;>
        simp [fig1SppFn] <;> omega
  let n : SkewPlanePartition fig1Shape :=
    { entry := fig1SppFn
      zero_of_mem := by
        rintro ⟨i, j⟩ hmem; rw [mem_fig1Shape] at hmem
        rcases hmem with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;>
          (rcases j with _ | _ | _ | j <;> first | rfl | omega)
      antitone_notMem := fun _ _ h1 _ hle ↦
        antitone_notMem_of_steps fig1Shape fig1SppFn hrow hcol h1 hle
      finite_support := by
        refine ((Finset.range 5 ×ˢ Finset.range 6).finite_toSet).subset ?_
        rintro ⟨i, j⟩ hne; simp only [Set.mem_ofPred_eq, ne_eq] at hne
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
        rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | _ | j <;>
          first | exact ⟨by omega, by omega⟩ | exact (hne rfl).elim }
  have hcard : fig1Shape.card = 8 := by
    change fig1Shape.cells.card = 8
    have hcells : fig1Shape.cells =
        (Finset.range 4 ×ˢ Finset.range 3).filter fun c ↦ c ∈ fig1Shape := by
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, mem_fig1Shape]
      exact ⟨fun h ↦ ⟨⟨by omega, by omega⟩, h⟩, fun h ↦ h.2⟩
    rw [hcells]; decide
  refine ⟨m, n, hcard, ?_, ?_⟩
  · have hm_sum : m.size = ∑ c ∈ Finset.range 4 ×ˢ Finset.range 3, fig1RppFn c.1 c.2 := by
      rw [ReversePlanePartition.size]
      symm
      rw [← Finset.sum_subset]
      · rintro ⟨i, j⟩ hc; rw [YoungDiagram.mem_cells, mem_fig1Shape] at hc
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
      · rintro ⟨i, j⟩ _ hc; exact m.zero_of_notMem hc
    rw [hm_sum]; decide
  · have hn_sub : n.support ⊆ Finset.range 5 ×ˢ Finset.range 6 := by
      rintro ⟨i, j⟩ hc; rw [SkewPlanePartition.mem_support] at hc
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | _ | j <;>
        first | exact ⟨by omega, by omega⟩ | exact (hc rfl).elim
    have hn_sum : n.size = ∑ c ∈ Finset.range 5 ×ˢ Finset.range 6, fig1SppFn c.1 c.2 :=
      n.size_eq_sum_of_subset hn_sub
    rw [hn_sum]; decide

/-! ### Box duality (`λ^D`) and bounded skew plane partitions (`spp^N(λ)`) -/

/-- The box-dual Young diagram `λ^D` inside `[0, N] × [0, N]`, whose cells are
`(N - i, N - j)` for `(i, j) ∈ [0, N]^2 \ λ`. -/
def dualDiagram (μ : YoungDiagram) (N : ℕ) (_hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) : YoungDiagram where
  cells := ((Finset.Iic N ×ˢ Finset.Iic N).filter fun c ↦ c ∉ μ).image
    fun c ↦ (N - c.1, N - c.2)
  isLowerSet := by
    rintro ⟨a₂, b₂⟩ ⟨a₁, b₁⟩ ⟨ha, hb⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Iic] at hmem ⊢
    rcases hmem with ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hnot⟩, heq⟩
    have h1 : N - i = a₂ := congrArg Prod.fst heq
    have h2 : N - j = b₂ := congrArg Prod.snd heq
    refine ⟨(N - a₁, N - b₁), ⟨⟨by omega, by omega⟩, fun hmem' ↦ hnot ?_⟩,
      Prod.ext (by omega) (by omega)⟩
    exact μ.up_left_mem (by omega) (by omega) hmem'

@[simp, grind =]
theorem mem_dualDiagram {μ : YoungDiagram} {N : ℕ}
    {hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N} {d : ℕ × ℕ} :
    d ∈ dualDiagram μ N hN ↔ d.1 ≤ N ∧ d.2 ≤ N ∧ (N - d.1, N - d.2) ∉ μ := by
  rcases d with ⟨a, b⟩
  simp only [dualDiagram, YoungDiagram.mem_mk, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Iic]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hnot⟩, heq⟩
    have h1 : N - i = a := congrArg Prod.fst heq
    have h2 : N - j = b := congrArg Prod.snd heq
    have ha : a ≤ N := by omega
    have hb : b ≤ N := by omega
    have hi' : N - a = i := by omega
    have hj' : N - b = j := by omega
    exact ⟨ha, hb, by rw [hi', hj']; exact hnot⟩
  · rintro ⟨ha, hb, hnot⟩
    exact ⟨(N - a, N - b), ⟨⟨by omega, by omega⟩, hnot⟩, Prod.ext (by omega) (by omega)⟩

theorem card_dualDiagram (μ : YoungDiagram) (N : ℕ) (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) :
    (dualDiagram μ N hN).card + μ.card = (N + 1) * (N + 1) := by
  have hinj : ∀ c₁ ∈ (Finset.Iic N ×ˢ Finset.Iic N).filter (fun c ↦ c ∉ μ),
      ∀ c₂ ∈ (Finset.Iic N ×ˢ Finset.Iic N).filter (fun c ↦ c ∉ μ),
      (N - c₁.1, N - c₁.2) = (N - c₂.1, N - c₂.2) → c₁ = c₂ := by
    rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at h1 h2
    rw [Prod.mk.injEq] at heq; ext <;> omega
  have hcard : (dualDiagram μ N hN).card =
      ((Finset.Iic N ×ˢ Finset.Iic N).filter fun c ↦ c ∉ μ).card :=
    Finset.card_image_of_injOn hinj
  have hsub : μ.cells ⊆ Finset.Iic N ×ˢ Finset.Iic N := fun c hc ↦ by
    rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]; exact hN c hc
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.Iic N ×ˢ Finset.Iic N) (p := fun c ↦ c ∈ μ)
  have hfilter : (Finset.Iic N ×ˢ Finset.Iic N).filter (fun c ↦ c ∈ μ) = μ.cells := by
    ext c; simp only [Finset.mem_filter, YoungDiagram.mem_cells]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  rw [hfilter] at hpart
  have hbox : (Finset.Iic N ×ˢ Finset.Iic N).card = (N + 1) * (N + 1) := by
    simp [Finset.card_product]
  rw [hcard, YoungDiagram.card]; omega

/-- Box-duality bijection between skew plane partitions of `μ` supported in `[0, N]^2` and
reverse plane partitions of `dualDiagram μ N hN`. -/
def sppInBoxEquivDualRpp (μ : YoungDiagram) (N : ℕ)
    (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) :
    {n : SkewPlanePartition μ // n.SupportedInBox N} ≃
      ReversePlanePartition (dualDiagram μ N hN) where
  toFun n :=
    { entry := fun a b ↦ if a ≤ N ∧ b ≤ N then n.1.entry (N - a) (N - b) else 0
      zero_of_notMem := by
        rintro ⟨a, b⟩ hnot; rw [mem_dualDiagram] at hnot
        split_ifs with hab
        · have hmem : (N - a, N - b) ∈ μ := by
            by_contra hnm; exact hnot ⟨hab.1, hab.2, hnm⟩
          exact n.1.zero_of_mem hmem
        · rfl
      monotone_mem := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2 ⟨ha, hb⟩; rw [mem_dualDiagram] at h1 h2
        rw [ite_eq_left ⟨h1.1, h1.2.1⟩, ite_eq_left ⟨h2.1, h2.2.1⟩]
        exact n.1.antitone_notMem h2.2.2 h1.2.2 ⟨by omega, by omega⟩ }
  invFun m :=
    ⟨{ entry := fun i j ↦ if i ≤ N ∧ j ≤ N then m.entry (N - i) (N - j) else 0
       zero_of_mem := by
         rintro ⟨i, j⟩ hmem
         have hij := hN (i, j) hmem; dsimp only at hij
         rw [ite_eq_left hij]
         refine m.zero_of_notMem (c := (N - i, N - j)) ?_
         rw [mem_dualDiagram]; dsimp only
         rintro ⟨_, _, hnot⟩
         rw [Nat.sub_sub_self hij.1, Nat.sub_sub_self hij.2] at hnot
         exact hnot hmem
       antitone_notMem := by
         rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h1 h2 ⟨hi, hj⟩
         by_cases h2b : i₂ ≤ N ∧ j₂ ≤ N
         · have h1b : i₁ ≤ N ∧ j₁ ≤ N := ⟨by omega, by omega⟩
           rw [ite_eq_left h1b, ite_eq_left h2b]
           refine m.monotone_mem (c₁ := (N - i₂, N - j₂)) (c₂ := (N - i₁, N - j₁)) ?_ ?_ ?_
           · rw [mem_dualDiagram]; dsimp only
             rw [Nat.sub_sub_self h2b.1, Nat.sub_sub_self h2b.2]
             exact ⟨by omega, by omega, h2⟩
           · rw [mem_dualDiagram]; dsimp only
             rw [Nat.sub_sub_self h1b.1, Nat.sub_sub_self h1b.2]
             exact ⟨by omega, by omega, h1⟩
           · exact ⟨by omega, by omega⟩
         · rw [ite_eq_right h2b]; exact Nat.zero_le _
       finite_support := by
         refine ((Finset.Iic N ×ˢ Finset.Iic N).finite_toSet).subset ?_
         rintro ⟨i, j⟩ hne; simp only [Set.mem_ofPred_eq, ne_eq] at hne
         simp only [Finset.coe_product, Finset.coe_Iic, Set.mem_prod, Set.mem_Iic]
         by_contra hnot; exact hne (ite_eq_right hnot) },
      fun i j hij ↦ ite_eq_right (by omega)⟩
  left_inv n := by
    apply Subtype.ext; ext i j; dsimp only
    split_ifs with hij h2
    · congr 1 <;> omega
    · omega
    · exact (n.2 i j (by omega)).symm
  right_inv m := by
    ext a b; dsimp only
    split_ifs with hab h2
    · congr 1 <;> omega
    · omega
    · refine (m.zero_of_notMem (c := (a, b)) ?_).symm; rw [mem_dualDiagram]; dsimp only; omega

@[simp]
theorem sppInBoxEquivDualRpp_apply_entry {μ : YoungDiagram} (N : ℕ)
    (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N)
    (n : {n : SkewPlanePartition μ // n.SupportedInBox N}) (a b : ℕ) :
    (sppInBoxEquivDualRpp μ N hN n).entry a b =
      if a ≤ N ∧ b ≤ N then n.1.entry (N - a) (N - b) else 0 := rfl

theorem sppInBoxEquivDualRpp_le_iff {μ : YoungDiagram} (N : ℕ)
    (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N)
    (n₁ n₂ : {n : SkewPlanePartition μ // n.SupportedInBox N}) :
    n₁ ≤ n₂ ↔ sppInBoxEquivDualRpp μ N hN n₁ ≤ sppInBoxEquivDualRpp μ N hN n₂ := by
  constructor
  · intro h a b; simp only [sppInBoxEquivDualRpp_apply_entry]
    split_ifs <;> [exact h (N - a) (N - b); exact le_rfl]
  · intro h i j
    by_cases hij : i ≤ N ∧ j ≤ N
    · have := h (N - i) (N - j)
      simp only [sppInBoxEquivDualRpp_apply_entry] at this
      rw [ite_eq_left ⟨by omega, by omega⟩] at this
      simpa [Nat.sub_sub_self hij.1, Nat.sub_sub_self hij.2] using this
    · rw [n₁.2 i j (by omega), n₂.2 i j (by omega)]

@[simp]
theorem sppInBoxEquivDualRpp_size {μ : YoungDiagram} (N : ℕ)
    (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N)
    (n : {n : SkewPlanePartition μ // n.SupportedInBox N}) :
    (sppInBoxEquivDualRpp μ N hN n).size = n.1.size := by
  have hsub : n.1.support ⊆ Finset.Iic N ×ˢ Finset.Iic N :=
    SkewPlanePartition.supportedInBox_iff_support_subset.mp n.2
  rw [n.1.size_eq_sum_of_subset hsub, ReversePlanePartition.size]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun c ↦ c ∉ μ)]
  · refine Finset.sum_bij (fun c _ ↦ (N - c.1, N - c.2)) ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at hc
      have h1 : c.1 ≤ N := hc.1.1; have h2 : c.2 ≤ N := hc.1.2
      rw [YoungDiagram.mem_cells, mem_dualDiagram]; dsimp only
      rw [Nat.sub_sub_self h1, Nat.sub_sub_self h2]
      exact ⟨by omega, by omega, hc.2⟩
    · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at h1 h2
      rw [Prod.mk.injEq] at heq; ext <;> omega
    · rintro ⟨a, b⟩ hab
      rw [YoungDiagram.mem_cells, mem_dualDiagram] at hab
      refine ⟨(N - a, N - b), ?_, Prod.ext (by omega) (by omega)⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
      exact ⟨⟨by omega, by omega⟩, hab.2.2⟩
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at hc
      have h1 : c.1 ≤ N := hc.1.1; have h2 : c.2 ≤ N := hc.1.2
      rw [sppInBoxEquivDualRpp_apply_entry, ite_eq_left ⟨by omega, by omega⟩,
        Nat.sub_sub_self h1, Nat.sub_sub_self h2]
  · intro c _ hne hmem; exact hne (n.1.zero_of_mem hmem)

theorem cellContent_dual (N i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    cellContent (N - i, N - j) = -cellContent (i, j) := by simp only [cellContent_mk]; omega

theorem internalHook_dualDiagram {μ : YoungDiagram} {N : ℕ}
    (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) {c : ℕ × ℕ} (hc1 : c.1 ≤ N) (hc2 : c.2 ≤ N) :
    internalHook (dualDiagram μ N hN) (N - c.1, N - c.2) =
      (externalHook μ c).image (fun d ↦ (N - d.1, N - d.2)) := by
  ext ⟨a, b⟩
  simp only [mem_internalHook, mem_dualDiagram, Finset.mem_image, mem_externalHook, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hnot⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨(N - a, N - b), ⟨hnot, Or.inl ⟨by omega, by omega⟩⟩, by omega, by omega⟩
    · exact ⟨(N - a, N - b), ⟨hnot, Or.inr ⟨by omega, by omega⟩⟩, by omega, by omega⟩
  · rintro ⟨⟨i, j⟩, ⟨hnot, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, rfl, rfl⟩
    · have hi : i ≤ N := by omega
      have hj : j ≤ N := by omega
      refine ⟨⟨by omega, by omega, ?_⟩, Or.inl ⟨by omega, by omega⟩⟩
      rwa [Nat.sub_sub_self hi, Nat.sub_sub_self hj]
    · have hi : i ≤ N := by omega
      have hj : j ≤ N := by omega
      refine ⟨⟨by omega, by omega, ?_⟩, Or.inr ⟨by omega, by omega⟩⟩
      rwa [Nat.sub_sub_self hi, Nat.sub_sub_self hj]

theorem contentSet_internalHook_dual {μ : YoungDiagram} {N : ℕ}
    (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) {c : ℕ × ℕ} (hc1 : c.1 ≤ N) (hc2 : c.2 ≤ N) :
    contentSet (internalHook (dualDiagram μ N hN) (N - c.1, N - c.2)) =
      (contentSet (externalHook μ c)).image Neg.neg := by
  rw [internalHook_dualDiagram hN hc1 hc2]
  ext k; simp only [mem_contentSet, Finset.mem_image]
  constructor
  · rintro ⟨d, ⟨e, he, rfl⟩, rfl⟩
    have he' := mem_externalHook.mp he
    have he1 : e.1 ≤ N := by rcases he'.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have he2 : e.2 ≤ N := by rcases he'.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    exact ⟨cellContent e, ⟨e, he, rfl⟩, (cellContent_dual N e.1 e.2 he1 he2).symm⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    have he' := mem_externalHook.mp he
    have he1 : e.1 ≤ N := by rcases he'.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have he2 : e.2 ≤ N := by rcases he'.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    exact ⟨(N - e.1, N - e.2), ⟨e, he, rfl⟩, cellContent_dual N e.1 e.2 he1 he2⟩

/-! ### Formal multivariable monomials and hook factors -/

/-- Grid-indexed formal monomial `∏_{□} q_□^{w_□}` in `MvPowerSeries (ℕ × ℕ) R`. -/
noncomputable def gridMonomial (R : Type*) [CommRing R] (w : (ℕ × ℕ) →₀ ℕ) :
    MvPowerSeries (ℕ × ℕ) R := MvPowerSeries.monomial w (1 : R)

/-- Grid-indexed exponent vector `(m_□)_{□ ∈ ℕ × ℕ}` of a reverse plane partition. -/
noncomputable def rppGridExp {μ : YoungDiagram} (m : ReversePlanePartition μ) : (ℕ × ℕ) →₀ ℕ :=
  Finsupp.onFinset μ.cells (fun c ↦ m.entry c.1 c.2) fun _ h ↦ by
    by_contra hnot; exact h (m.zero_of_notMem hnot)

@[simp]
theorem rppGridExp_apply {μ : YoungDiagram} (m : ReversePlanePartition μ) (c : ℕ × ℕ) :
    rppGridExp m c = m.entry c.1 c.2 := rfl

theorem rppGridExp_injective (μ : YoungDiagram) :
    Function.Injective (rppGridExp (μ := μ)) := by
  intro m₁ m₂ h; ext i j; exact DFunLike.congr_fun h (i, j)

/-- Grid-indexed exponent vector `(n_□)_{□ ∈ ℕ × ℕ}` of a skew plane partition. -/
noncomputable def sppGridExp {μ : YoungDiagram} (n : SkewPlanePartition μ) : (ℕ × ℕ) →₀ ℕ :=
  Finsupp.onFinset n.support (fun c ↦ n.entry c.1 c.2) fun _ h ↦
    SkewPlanePartition.mem_support.mpr h

@[simp]
theorem sppGridExp_apply {μ : YoungDiagram} (n : SkewPlanePartition μ) (c : ℕ × ℕ) :
    sppGridExp n c = n.entry c.1 c.2 := rfl

theorem sppGridExp_injective (μ : YoungDiagram) :
    Function.Injective (sppGridExp (μ := μ)) := by
  intro n₁ n₂ h; ext i j; exact DFunLike.congr_fun h (i, j)

/-- Exponent vector in `ℤ →₀ ℕ` obtained by summing `single (cellContent c) 1` over `c ∈ s`. -/
noncomputable def contentExpOfFinset (s : Finset (ℕ × ℕ)) : ℤ →₀ ℕ :=
  ∑ c ∈ s, Finsupp.single (cellContent c) 1

@[simp]
theorem contentExpOfFinset_apply (s : Finset (ℕ × ℕ)) (k : ℤ) :
    contentExpOfFinset s k = (s.filter fun c ↦ cellContent c = k).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contentExpOfFinset]
  | insert a s ha ih =>
    simp only [contentExpOfFinset, Finset.sum_insert ha, Finsupp.add_apply] at ih ⊢
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hmem ↦ ha (Finset.mem_filter.mp hmem).1)]
      simp [h, ih, add_comm]
    · simp [h, ih]

theorem contentExpOfFinset_ne_zero_of_nonempty {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) :
    contentExpOfFinset s ≠ 0 := by
  obtain ⟨c, hc⟩ := hs; intro h
  have := DFunLike.congr_fun h (cellContent c)
  rw [contentExpOfFinset_apply, Finsupp.coe_zero, Pi.zero_apply] at this
  have hpos : 0 < (s.filter fun d ↦ cellContent d = cellContent c).card :=
    Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  omega

/-- Content-indexed hook monomial `p_{□, λ} = ∏_{(i, j) ∈ H_λ(□)} q_{j - i}` in
`MvPowerSeries ℤ R`. -/
noncomputable def hookContentMonomial (R : Type*) [CommRing R] (μ : YoungDiagram)
    (c : ℕ × ℕ) : MvPowerSeries ℤ R :=
  MvPowerSeries.monomial (contentExpOfFinset (boxHook μ c)) (1 : R)

@[simp]
theorem constantCoeff_hookContentMonomial (R : Type*) [CommRing R] (μ : YoungDiagram)
    (c : ℕ × ℕ) :
    MvPowerSeries.constantCoeff (hookContentMonomial R μ c) = 0 := by
  classical
  rw [hookContentMonomial, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_monomial, ite_eq_right]
  intro h; exact (contentExpOfFinset_ne_zero_of_nonempty (boxHook_nonempty μ c)) h.symm

/-- Content-indexed hook factor `1 / (1 - p_{□, λ})` in `MvPowerSeries ℤ R`. -/
noncomputable def hookContentFactor (R : Type*) [CommRing R] (μ : YoungDiagram) (c : ℕ × ℕ) :
    MvPowerSeries ℤ R :=
  (1 - hookContentMonomial R μ c).invOfUnit 1

@[simp]
theorem constantCoeff_one_sub_hookContentMonomial (R : Type*) [CommRing R] (μ : YoungDiagram)
    (c : ℕ × ℕ) :
    MvPowerSeries.constantCoeff (1 - hookContentMonomial R μ c) = 1 := by
  simp [map_sub, map_one, constantCoeff_hookContentMonomial]

@[simp]
theorem one_sub_hookContentMonomial_mul_hookContentFactor (R : Type*) [CommRing R]
    (μ : YoungDiagram) (c : ℕ × ℕ) :
    (1 - hookContentMonomial R μ c) * hookContentFactor R μ c = 1 :=
  MvPowerSeries.mul_invOfUnit _ 1 (by simp)

/-- Content-indexed exponent vector `∑_{□ ∈ μ} m_□ · e_{j - i}` of a reverse plane partition. -/
noncomputable def rppContentExp {μ : YoungDiagram} (m : ReversePlanePartition μ) : ℤ →₀ ℕ :=
  (rppGridExp m).mapDomain cellContent

theorem rppContentExp_eq_sum {μ : YoungDiagram} (m : ReversePlanePartition μ) :
    rppContentExp m = ∑ c ∈ μ.cells, Finsupp.single (cellContent c) (m.entry c.1 c.2) := by
  rw [rppContentExp, Finsupp.mapDomain, Finsupp.sum]
  refine Finset.sum_subset ?_ ?_
  · intro c hc; rw [Finsupp.mem_support_iff, rppGridExp_apply] at hc
    by_contra hnot; exact hc (m.zero_of_notMem hnot)
  · intro c _ hc; rw [Finsupp.mem_support_iff, rppGridExp_apply, not_not] at hc; simp [hc]

/-- Content-indexed exponent vector `∑_{□ ∉ μ} n_□ · e_{j - i}` of a skew plane partition. -/
noncomputable def sppContentExp {μ : YoungDiagram} (n : SkewPlanePartition μ) : ℤ →₀ ℕ :=
  (sppGridExp n).mapDomain cellContent

theorem sppContentExp_eq_sum {μ : YoungDiagram} (n : SkewPlanePartition μ) :
    sppContentExp n = ∑ c ∈ n.support, Finsupp.single (cellContent c) (n.entry c.1 c.2) := by
  rw [sppContentExp, Finsupp.mapDomain, Finsupp.sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext c; simp [Finsupp.mem_support_iff, SkewPlanePartition.mem_support]

/-- Refined two-variable hook monomial `x^{a + 1} y^ℓ` in `MvPowerSeries (Fin 2) R`, where
`x = X 0` and `y = X 1`. -/
noncomputable def refinedHookMonomial (R : Type*) [CommRing R] (a ℓ : ℕ) :
    MvPowerSeries (Fin 2) R :=
  (MvPowerSeries.X (0 : Fin 2)) ^ (a + 1) * (MvPowerSeries.X (1 : Fin 2)) ^ ℓ

theorem refinedHookMonomial_eq_monomial (R : Type*) [CommRing R] (a ℓ : ℕ) :
    refinedHookMonomial R a ℓ =
      MvPowerSeries.monomial (Finsupp.single 0 (a + 1) + Finsupp.single 1 ℓ) (1 : R) := by
  rw [refinedHookMonomial, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, mul_one]

@[simp]
theorem constantCoeff_refinedHookMonomial (R : Type*) [CommRing R] (a ℓ : ℕ) :
    MvPowerSeries.constantCoeff (refinedHookMonomial R a ℓ) = 0 := by
  simp [refinedHookMonomial, map_mul, map_pow, MvPowerSeries.constantCoeff_X]

open scoped MvPowerSeries.WithPiTopology in
theorem isTopologicallyNilpotent_refinedHookMonomial (R : Type*) [CommRing R]
    [TopologicalSpace R] (a ℓ : ℕ) :
    IsTopologicallyNilpotent (refinedHookMonomial R a ℓ) :=
  MvPowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
    (constantCoeff_refinedHookMonomial R a ℓ)

open scoped MvPowerSeries.WithPiTopology in
theorem summable_pow_refinedHookMonomial (R : Type*) [CommRing R] [TopologicalSpace R]
    (a ℓ : ℕ) : Summable (fun k : ℕ ↦ (refinedHookMonomial R a ℓ) ^ k) :=
  MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
    (constantCoeff_refinedHookMonomial R a ℓ)

/-- Refined two-variable hook factor `1 / (1 - x^{a + 1} y^ℓ)` in `MvPowerSeries (Fin 2) R`. -/
noncomputable def refinedHookFactor (R : Type*) [CommRing R] (a ℓ : ℕ) :
    MvPowerSeries (Fin 2) R :=
  (1 - refinedHookMonomial R a ℓ).invOfUnit 1

@[simp]
theorem constantCoeff_one_sub_refinedHookMonomial (R : Type*) [CommRing R] (a ℓ : ℕ) :
    MvPowerSeries.constantCoeff (1 - refinedHookMonomial R a ℓ) = 1 := by
  simp [map_sub, map_one, constantCoeff_refinedHookMonomial]

@[simp]
theorem one_sub_refinedHookMonomial_mul_refinedHookFactor (R : Type*) [CommRing R] (a ℓ : ℕ) :
    (1 - refinedHookMonomial R a ℓ) * refinedHookFactor R a ℓ = 1 :=
  MvPowerSeries.mul_invOfUnit _ 1 (by simp)

@[simp]
theorem refinedHookFactor_mul_one_sub_refinedHookMonomial (R : Type*) [CommRing R] (a ℓ : ℕ) :
    refinedHookFactor R a ℓ * (1 - refinedHookMonomial R a ℓ) = 1 :=
  MvPowerSeries.invOfUnit_mul _ 1 (by simp)

/-- Univariate hook factor `1 / (1 - q^h)` in `PowerSeries R` for `0 < h`. -/
noncomputable def unrefinedHookFactor (R : Type*) [CommRing R] (h : ℕ) (_hh : 0 < h) :
    PowerSeries R :=
  (1 - (PowerSeries.X : PowerSeries R) ^ h).invOfUnit 1

@[simp]
theorem constantCoeff_one_sub_X_pow (R : Type*) [CommRing R] {h : ℕ} (hh : 0 < h) :
    PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries R) ^ h) = 1 := by
  have hne : h ≠ 0 := hh.ne'
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hne, sub_zero]

@[simp]
theorem one_sub_X_pow_mul_unrefinedHookFactor (R : Type*) [CommRing R] {h : ℕ} (hh : 0 < h) :
    (1 - (PowerSeries.X : PowerSeries R) ^ h) * unrefinedHookFactor R h hh = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [hh])

@[simp]
theorem unrefinedHookFactor_mul_one_sub_X_pow (R : Type*) [CommRing R] {h : ℕ} (hh : 0 < h) :
    unrefinedHookFactor R h hh * (1 - (PowerSeries.X : PowerSeries R) ^ h) = 1 :=
  PowerSeries.invOfUnit_mul _ 1 (by simp [hh])

end Papers.arxiv_2603_29435
